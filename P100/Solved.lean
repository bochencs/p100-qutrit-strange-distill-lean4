module
public import P100.Routes
public import P100.Test0
public import P100.Test1
public import P100.Test2
public import P100.Test3
public import P100.Test4
public import P100.Test5
public import P100.Test6
public import P100.Test7
public import P100.Test8
public import P100.Test9
public import P100.Test10
public import P100.Test11
public import P100.Test12
public import P100.Test13
public import P100.Test14
public import P100.Test15
public import P100.Test16
public import P100.Test17
public import P100.Test18
public import P100.Test19
public import P100.Test20
public import P100.Test21
public import P100.Test22
public import P100.Test23
public import P100.Test24
public import P100.Test25
public import P100.Test26
public import P100.Test27
public import P100.Test28
public import P100.Test29
public import P100.Test30
public import P100.Test31
public import P100.Test32
public import P100.Test33
public import P100.Test34
public import P100.Test35
public import P100.Test36
public import P100.Test37
public import P100.Test38
public import P100.Test39
public import P100.Test40
public import P100.Test41
public import P100.Test42
public import P100.Test43
public import P100.Test44
public import P100.Test45
public import P100.Test46
public import P100.Test47
public import P100.Test48
public import P100.Test49
public import P100.Test50
public import P100.Test51
public import P100.Test52
public import P100.Test53
public import P100.Test54
public import P100.Test55
public import P100.Test56
public import P100.Test57
public import P100.Test58
public import P100.Test59
public import P100.Test60
public import P100.Test61
public import P100.Test62
public import P100.Test63
public import P100.Test64
public import P100.Test65
public import P100.Test66
public import P100.Test67
public import P100.Test68
public import P100.Test69
public import P100.Test70
public import P100.Test71
public import P100.Test72
public import P100.Test73
public import P100.Test74
public import P100.Test75
public import P100.Test76
public import P100.Test77
public import P100.Test78
public import P100.Test79
public import P100.Test80
public import P100.Test81
public import P100.Test82
public import P100.Test83
public import P100.Test84
public import P100.Test85
public import P100.Test86
public import P100.Test87
public import P100.Test88
public import P100.Test89
public import P100.Test90
public import P100.Test91
public import P100.Test92
public import P100.Test93
public import P100.Test94
public import P100.Test95
public import P100.Test96
public import P100.Test97
public import P100.Test98
public import P100.Test99
public import P100.Test100
public import P100.Test101
public import P100.Test102
public import P100.Test103
public import P100.Test104
public import P100.Test105
public import P100.Test106
public import P100.Test107
public import P100.Test108
public import P100.Test109
public import P100.Test110
public import P100.Test111
public import P100.Test112
public import P100.Test113
public import P100.Test114
public import P100.Test115
public import P100.Test116
public import P100.Test117
public import P100.Test118
public import P100.Test119
public import P100.Test120
public import P100.Test121
public import P100.Test122
public import P100.Test123
public import P100.Test124
public import P100.Test125
public import P100.Test126
public import P100.Test127
public import P100.Test128
public import P100.Test129
public import P100.Test130
public import P100.Test131
public import P100.Test132
public import P100.Test133
public import P100.Test134
public import P100.Test135
public import P100.Test136
public import P100.Test137
public import P100.Test138
public import P100.Test139
public import P100.Test140
public import P100.Test141
public import P100.Test142
public import P100.Test143
public import P100.Test144
public import P100.Test145
public import P100.Test146
public import P100.Test147
public import P100.Test148
public import P100.Test149
public import P100.Test150
public import P100.Test151
public import P100.Test152
public import P100.Test153
public import P100.Test154
public import P100.Test155
public import P100.Test156
public import P100.Test157
public import P100.Test158
public import P100.Test159
public import P100.Test160
public import P100.Test161
public import P100.Test162
public import P100.Test163
public import P100.Test164
public import P100.Test165
public import P100.Test166
public import P100.Test167
public import P100.Test168
public import P100.Test169
public import P100.Test170
public import P100.Test171
public import P100.Test172
public import P100.Test173
public import P100.Test174
public import P100.Test175
public import P100.Test176
public import P100.Test177
public import P100.Test178
public import P100.Test179
public import P100.Test180
public import P100.Test181
public import P100.Test182
public import P100.Test183
public import P100.Test184
public import P100.Test185
public import P100.Test186
public import P100.Test187
public import P100.Test188
public import P100.Test189
public import P100.Test190
public import P100.Test191
public import P100.Test192
public import P100.Test193
public import P100.Test194
@[expose] public section
namespace P100.Exact
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem solved1 : ∀ pair ∈ options1, ∃ cert,
    checkThirds (root 1) pair.1 (suffix pair.2) cert = true := by
  intro pair mem
  simp only [options1, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, triples0⟩
  · exact ⟨_, triples1⟩
  · exact ⟨_, triples2⟩
  · exact ⟨_, triples3⟩
  · exact ⟨_, triples4⟩
  · exact ⟨_, triples5⟩
  · exact ⟨_, triples6⟩
  · exact ⟨_, triples7⟩
  · exact ⟨_, triples8⟩
  · exact ⟨_, triples9⟩
  · exact ⟨_, triples10⟩
theorem solved2 : ∀ pair ∈ options2, ∃ cert,
    checkThirds (root 2) pair.1 (suffix pair.2) cert = true := by
  intro pair mem
  simp only [options2, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, triples11⟩
  · exact ⟨_, triples12⟩
  · exact ⟨_, triples13⟩
  · exact ⟨_, triples14⟩
  · exact ⟨_, triples15⟩
  · exact ⟨_, triples16⟩
  · exact ⟨_, triples17⟩
  · exact ⟨_, triples18⟩
  · exact ⟨_, triples19⟩
  · exact ⟨_, triples20⟩
  · exact ⟨_, triples21⟩
  · exact ⟨_, triples22⟩
  · exact ⟨_, triples23⟩
  · exact ⟨_, triples24⟩
  · exact ⟨_, triples25⟩
  · exact ⟨_, triples26⟩
  · exact ⟨_, triples27⟩
  · exact ⟨_, triples28⟩
  · exact ⟨_, triples29⟩
  · exact ⟨_, triples30⟩
  · exact ⟨_, triples31⟩
  · exact ⟨_, triples32⟩
  · exact ⟨_, triples33⟩
  · exact ⟨_, triples34⟩
theorem solved3 : ∀ pair ∈ options3, ∃ cert,
    checkThirds (root 3) pair.1 (suffix pair.2) cert = true := by
  intro pair mem
  simp only [options3, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, triples35⟩
  · exact ⟨_, triples36⟩
  · exact ⟨_, triples37⟩
  · exact ⟨_, triples38⟩
  · exact ⟨_, triples39⟩
  · exact ⟨_, triples40⟩
  · exact ⟨_, triples41⟩
  · exact ⟨_, triples42⟩
  · exact ⟨_, triples43⟩
  · exact ⟨_, triples44⟩
  · exact ⟨_, triples45⟩
  · exact ⟨_, triples46⟩
  · exact ⟨_, triples47⟩
  · exact ⟨_, triples48⟩
  · exact ⟨_, triples49⟩
  · exact ⟨_, triples50⟩
  · exact ⟨_, triples51⟩
  · exact ⟨_, triples52⟩
  · exact ⟨_, triples53⟩
  · exact ⟨_, triples54⟩
  · exact ⟨_, triples55⟩
  · exact ⟨_, triples56⟩
theorem solved4 : ∀ pair ∈ options4, ∃ cert,
    checkThirds (root 4) pair.1 (suffix pair.2) cert = true := by
  intro pair mem
  simp only [options4, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, triples57⟩
  · exact ⟨_, triples58⟩
  · exact ⟨_, triples59⟩
  · exact ⟨_, triples60⟩
  · exact ⟨_, triples61⟩
  · exact ⟨_, triples62⟩
  · exact ⟨_, triples63⟩
  · exact ⟨_, triples64⟩
  · exact ⟨_, triples65⟩
  · exact ⟨_, triples66⟩
  · exact ⟨_, triples67⟩
  · exact ⟨_, triples68⟩
  · exact ⟨_, triples69⟩
  · exact ⟨_, triples70⟩
  · exact ⟨_, triples71⟩
  · exact ⟨_, triples72⟩
  · exact ⟨_, triples73⟩
  · exact ⟨_, triples74⟩
  · exact ⟨_, triples75⟩
  · exact ⟨_, triples76⟩
theorem solved5 : ∀ pair ∈ options5, ∃ cert,
    checkThirds (root 5) pair.1 (suffix pair.2) cert = true := by
  intro pair mem
  simp only [options5, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, triples77⟩
  · exact ⟨_, triples78⟩
  · exact ⟨_, triples79⟩
  · exact ⟨_, triples80⟩
  · exact ⟨_, triples81⟩
  · exact ⟨_, triples82⟩
  · exact ⟨_, triples83⟩
  · exact ⟨_, triples84⟩
  · exact ⟨_, triples85⟩
  · exact ⟨_, triples86⟩
  · exact ⟨_, triples87⟩
  · exact ⟨_, triples88⟩
  · exact ⟨_, triples89⟩
  · exact ⟨_, triples90⟩
  · exact ⟨_, triples91⟩
  · exact ⟨_, triples92⟩
  · exact ⟨_, triples93⟩
  · exact ⟨_, triples94⟩
theorem solved6 : ∀ pair ∈ options6, ∃ cert,
    checkThirds (root 6) pair.1 (suffix pair.2) cert = true := by
  intro pair mem
  simp only [options6, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, triples95⟩
  · exact ⟨_, triples96⟩
  · exact ⟨_, triples97⟩
  · exact ⟨_, triples98⟩
  · exact ⟨_, triples99⟩
  · exact ⟨_, triples100⟩
  · exact ⟨_, triples101⟩
  · exact ⟨_, triples102⟩
  · exact ⟨_, triples103⟩
  · exact ⟨_, triples104⟩
  · exact ⟨_, triples105⟩
  · exact ⟨_, triples106⟩
  · exact ⟨_, triples107⟩
  · exact ⟨_, triples108⟩
  · exact ⟨_, triples109⟩
  · exact ⟨_, triples110⟩
  · exact ⟨_, triples111⟩
  · exact ⟨_, triples112⟩
  · exact ⟨_, triples113⟩
  · exact ⟨_, triples114⟩
  · exact ⟨_, triples115⟩
  · exact ⟨_, triples116⟩
theorem solved7 : ∀ pair ∈ options7, ∃ cert,
    checkThirds (root 7) pair.1 (suffix pair.2) cert = true := by
  intro pair mem
  simp only [options7, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, triples117⟩
  · exact ⟨_, triples118⟩
  · exact ⟨_, triples119⟩
  · exact ⟨_, triples120⟩
  · exact ⟨_, triples121⟩
  · exact ⟨_, triples122⟩
  · exact ⟨_, triples123⟩
  · exact ⟨_, triples124⟩
  · exact ⟨_, triples125⟩
  · exact ⟨_, triples126⟩
  · exact ⟨_, triples127⟩
  · exact ⟨_, triples128⟩
  · exact ⟨_, triples129⟩
  · exact ⟨_, triples130⟩
  · exact ⟨_, triples131⟩
  · exact ⟨_, triples132⟩
  · exact ⟨_, triples133⟩
  · exact ⟨_, triples134⟩
  · exact ⟨_, triples135⟩
  · exact ⟨_, triples136⟩
  · exact ⟨_, triples137⟩
  · exact ⟨_, triples138⟩
  · exact ⟨_, triples139⟩
  · exact ⟨_, triples140⟩
  · exact ⟨_, triples141⟩
  · exact ⟨_, triples142⟩
  · exact ⟨_, triples143⟩
  · exact ⟨_, triples144⟩
  · exact ⟨_, triples145⟩
  · exact ⟨_, triples146⟩
  · exact ⟨_, triples147⟩
  · exact ⟨_, triples148⟩
  · exact ⟨_, triples149⟩
  · exact ⟨_, triples150⟩
  · exact ⟨_, triples151⟩
  · exact ⟨_, triples152⟩
theorem solved8 : ∀ pair ∈ options8, ∃ cert,
    checkThirds (root 8) pair.1 (suffix pair.2) cert = true := by
  intro pair mem
  simp only [options8, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, triples153⟩
  · exact ⟨_, triples154⟩
  · exact ⟨_, triples155⟩
  · exact ⟨_, triples156⟩
  · exact ⟨_, triples157⟩
  · exact ⟨_, triples158⟩
  · exact ⟨_, triples159⟩
  · exact ⟨_, triples160⟩
  · exact ⟨_, triples161⟩
  · exact ⟨_, triples162⟩
theorem solved9 : ∀ pair ∈ options9, ∃ cert,
    checkThirds (root 9) pair.1 (suffix pair.2) cert = true := by
  intro pair mem
  simp only [options9, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, triples163⟩
  · exact ⟨_, triples164⟩
  · exact ⟨_, triples165⟩
  · exact ⟨_, triples166⟩
  · exact ⟨_, triples167⟩
  · exact ⟨_, triples168⟩
  · exact ⟨_, triples169⟩
  · exact ⟨_, triples170⟩
  · exact ⟨_, triples171⟩
  · exact ⟨_, triples172⟩
  · exact ⟨_, triples173⟩
  · exact ⟨_, triples174⟩
theorem solved10 : ∀ pair ∈ options10, ∃ cert,
    checkThirds (root 10) pair.1 (suffix pair.2) cert = true := by
  intro pair mem
  simp only [options10, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, triples175⟩
  · exact ⟨_, triples176⟩
  · exact ⟨_, triples177⟩
  · exact ⟨_, triples178⟩
  · exact ⟨_, triples179⟩
  · exact ⟨_, triples180⟩
  · exact ⟨_, triples181⟩
  · exact ⟨_, triples182⟩
  · exact ⟨_, triples183⟩
  · exact ⟨_, triples184⟩
  · exact ⟨_, triples185⟩
  · exact ⟨_, triples186⟩
  · exact ⟨_, triples187⟩
  · exact ⟨_, triples188⟩
  · exact ⟨_, triples189⟩
  · exact ⟨_, triples190⟩
theorem solved11 : ∀ pair ∈ options11, ∃ cert,
    checkThirds (root 11) pair.1 (suffix pair.2) cert = true := by
  intro pair mem
  simp only [options11, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ⟨_, triples191⟩
  · exact ⟨_, triples192⟩
  · exact ⟨_, triples193⟩
  · exact ⟨_, triples194⟩
end P100.Exact
