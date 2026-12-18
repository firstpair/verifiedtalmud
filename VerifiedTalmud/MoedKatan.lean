import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
# Mourning before a festival and news received during it

SOURCE: Moed Katan 19a:6, 19b:2–7. The Mishnah gives eight days for
lifting the thirty-day restriction at a festival. Abba Shaul lets the
seventh count in both periods. Abaye and Rava differ on day seven
while both accept partial credit on day thirty.

DISPUTE: Moed Katan 20a:12–13, 20b:4. Rabbi Akiva distinguishes news
received within thirty days from later news. Rabbi Yohanan adopts this
distinction. Jerusalem Talmud Moed Katan 3:5:15, Venice edition, also
reports Rabbi Yohanan adopting thirty days, against a twelve-month
alternative. At 3:5:16 the colleagues and Rabbi Yose differ when the
thirtieth day passes during a festival. The Bavli names Rabbi Yose bar
Avin. We compare their results without identifying the unnamed patronymic
of the Jerusalem speaker with the Bavli's.

MODELING: We compare counts, not rulings for practice. The first model
tests thresholds after part of a numbered mourning day has elapsed.
It excludes special Sabbath cases and questions about missed haircuts.
The second model uses positive day numbers from the death, with day
thirty inside the recent interval. It concerns ordinary relatives and
the initial mourning period only. A seven-day result carries separate
thirty-day restrictions, not added to the seven. The one-day result
does not require twenty-four hours. No parental exceptions are modeled.
-/

namespace Talmud.MoedKatan
open Catalog

inductive Boundary
  | seven | thirty
  deriving DecidableEq

def Boundary.day : Boundary → Nat
  | .seven => 7
  | .thirty => 30

def credits (p : Person) (b : Boundary) : Prop :=
  p = Catalog.«abba-shaul» ∨ p = Catalog.«abaye» ∨ (p = Catalog.«rava» ∧ b = .thirty)

def reached (p : Person) (b : Boundary) (d : Nat) : Prop :=
  b.day < d ∨ (b.day = d ∧ credits p b)

def attribution15 : List String := ["אֵית", "תַּנָּיֵי", "תַנֵּי.", "שְׁמוּעָה", "קְרוֹבָה", "בְתוֹךְ", "שְׁלֹשִׁים.", "וּרְחוֹקָה", "לְאַחַר", "שְׁלֹשִׁים.", "אֵית", "תַּנָּיֵי", "תַנֵּי.", "שְׁמוּעָה", "קְרוֹבָה", "בְתוֹךְ", "שְׁנֵים", "עַשָׂר", "חוֹדֶשׁ.", "וּרְחוֹקָה", "לְאַחַר", "שְׁנֵים", "עַשָׂר", "חוֹדֶשׁ.", "רִבִּי", "אַבָּהוּ", "בִשֵׁם", "רִבִּי", "יוֹחָנָן.", "הֲלָכָה", "כְדִבְרֵי", "מִי", "שֶׁהוּא", "אוֹמֵר.", "שְׁמוּעָה", "קְרוֹבָה", "בְתוֹךְ", "שְׁלֹשִׁים", "וּרְחוֹקָה", "לְאַחַר", "שְׁלֹשִׁים."]
def attribution16 : List String := ["הֲרֵי", "שֶׁשָּׁמַע", "שֶׁמֵּת", "לוֹ", "מֵת", "בָּרֶגֶל.", "לֹא", "הִסְפִּיקוּ", "יְמֵי", "הָרֶגֶל", "לָצֵאת", "עַד", "שֶׁשָּׁלְמוּ", "לֹו", "שְׁלֹשִׁים.", "חֲבֵרַיָיא", "אָמְרֵי.", "מִכֵּיוָן", "שֶׁשָּׁמַע", "בְּתוֹךְ", "שְׁלֹשִׁים", "מוֹנֶה", "שִׁבְעָה", "לְאַחַר", "שְׁלֹשִׁים.", "אָמַר", "לוֹן", "רִבִּי", "יוֹסֵי.", "מִכֵּיוָן", "שֶׁשָּׁמַע", "בְּשָׁעָה", "שֶׁאֵינוֹ", "יָכוֹל", "לְהִתְאַבֵּל", "כְּמִי", "שֶׁשָּׁמַע", "לְאַחַר", "שְׁלֹשִׁים.", "[וְ]אֵין", "לוֹ", "אֶלָּא", "יוֹם", "אֶחָד", "בִּלְבַד.", "רִבִּי", "אִידִי", "דְקַיְסָרִין", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן.", "בָּאָת", "לוֹ", "שְׁמוּעָה", "קְרוֹבָה", "בַשַּׁבָּת.", "קוֹרֵעַ", "לְמָחָר", "וּמִתְאַבֵּל.", "אָמַר", "רִבִּי", "חֲנַנְיָה.", "אֵינוֹ", "מִתְאַבֵּל.", "אָמַר", "לֵיהּ", "רִבִּי", "מָנָא.", "וְיֵשׁ", "קְרִיעָה", "בְלֹא", "אֵיבוּל.", "שֶׁכֵּן", "עַל", "אָבִיו", "וְעַל", "אִמּוֹ", "אֲפִילוּ", "לְאַחַר", "כַּמָּה", "חַיָיב", "לִקְרוֹעַ.", "רִבִּי", "אַבְּהוּ", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן.", "אֲפִילוּ", "טְפֵילָה", "לַטְּפֵילָה", "אָסוּר", "בְּתִגְלַחַת.", "כְּהָדָא", "רִבִּי", "מָנָא", "הֲוָה", "בְקַיְסָרִין.", "שֶׁמַע", "דִּדְמָךְ", "בַּר", "בְּרֵיהּ", "וַאֲזַל", "וּסְפַד.", "אָמְרוּן", "לֵיהּ.", "לֹא", "כֵן", "אַלְפָּן", "רִבִּי.", "אֲפִילוּ", "טְפֵילָה", "בִּטְפֵילָה", "אָסוּר", "בְּתִגְלַחַת.", "אֲמַר", "לוֹן.", "בְּאִינּוּן", "דַּהֲווֹן", "גַּבֵּיהּ.", "אֲנָן", "לָא", "הֲוִינָן", "גַּבֵּיהּ.", "רִבִּי", "אֶבודַמִי", "בַּר", "טוֹבִי", "בְשֵׁם", "רִבִּי", "אַבָּהוּ.", "וַאֲפִילוּ", "טְפֵילָה", "לַטְּפֵילָה", "חַיָיב", "לִקְרוֹעַ.", "דְּאָמַר", "רִבִּי", "אַבָּהוּ.", "הֵאָנֵק", "דּוֹם", "מִיכָּן", "שֶׁהוּא", "צָרִיךְ", "לְצַוֵוחַ.", "מֵתִים", "אֵבֶל", "לֹא", "תַעֲשֶׂה.", "מִיכָּן", "שֶׁהוּא", "צָרִיךְ", "לְהִתְאַבֵּל.", "פְּאֵרְךָ", "חֲבוֹשׁ", "עָלֶיךָ.", "אִית", "דְּבָעֵי", "מֵימַר.", "אֵילּוּ", "הַתְּפִילִּין.", "אִית", "דְּבָעֵי", "מֵימַר.", "זֶה", "הַגִּיהוּץ.", "מָאן", "דְּאָמַר.", "אֵילּוּ", "הַתְּפִילִּין.", "אִי", "מַה", "הַתְּפִילִּין", "לִשְׁנֵי", "יָמִים.", "אַף", "הָאֵבֶל", "לִשְׁנֵי", "יָמִים.", "מָאן", "דְּאָמַר.", "זֶה", "הַגִּיהוּץ.", "אִי", "מַה", "הַגִּיהוּץ", "שְׁלֹשִׁים", "יוֹם.", "אַף", "הָאֵבֶל", "שְׁלֹשִׁים.", "וּנְעָלֶיךָ", "תָּשִׂים", "בְּרַגְלֶיךָ.", "מִיכָּן", "שֶׁהוּא", "אָסוּר", "בִּנְעִילַת", "הַסַּנְדַּל.", "וְלֹא", "תַעְטֶה", "עַל", "שָׂפָם.", "מִיכָּן", "שֶׁהוּא", "צָרִיךְ", "לְכַסּוֹת", "אֶת", "פִּיו.", "וִיכַסֶּינָּה", "מִלְרַע.", "אָמַר", "רַב", "חִסְדָּא.", "דְּלָא", "יְהַווּן", "אָמְרִין.", "פּוּמֵיהּ", "הוּא", "חֲשַׁשׁ.", "וְלֶחֶם", "אֲנָשִׁים", "לֹא", "תֹאכֵל.", "מִיכָּן", "שֶׁהַקְּטַנִּים", "הוֹלְכִין", "אֶצֶל", "הַגְּדוֹלִים.", "וּמְנַיִין", "שֶׁהַגְּדוֹלִים", "הוֹלְכִין", "אֶצֶל", "הַקְּטַנִּים.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק.", "כְּתִיב", "כִּי", "כֹה", "אָמַר", "יי", "אַל", "תָּבוֹא", "בֵּית", "מַרְזֵחַ", "וגו׳."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution15.drop 24).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «yose-festival-news» then decide ((attribution16.drop 27).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  if p = «idi-of-caesarea» then decide ((attribution16.drop 45).take 3 = ["רִבִּי", "אִידִי", "דְקַיְסָרִין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution16.drop 47).take 4 = ["דְקַיְסָרִין", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution16.drop 60).take 2 = ["רִבִּי", "חֲנַנְיָה."]) else
  if p = «mana-mourning-count» then decide ((attribution16.drop 93).take 3 = ["רִבִּי", "מָנָא", "הֲוָה"]) else
  if p = «rebbi-eudaimon-b-tobi» then decide ((attribution16.drop 123).take 4 = ["רִבִּי", "אֶבודַמִי", "בַּר", "טוֹבִי"]) else
  if p = «ezekiel» then decide ((attribution16.drop 138).take 2 = ["הֵאָנֵק", "דּוֹם"]) else
  if p = «rav-chisda» then decide ((attribution16.drop 211).take 2 = ["רַב", "חִסְדָּא."]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((attribution16.drop 234).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק."]) else
  if p = «jeremiah» then decide ((attribution16.drop 244).take 4 = ["אַל", "תָּבוֹא", "בֵּית", "מַרְזֵחַ"]) else
  false

def abbahu16 (p : Person) : Bool := decide (p = «rabbi-abahu» ∧ (attribution16.drop 128).take 2 = ["רִבִּי", "אַבָּהוּ."])

def attribution6 : List String := ["אמר", "אביי", "הלכה", "כאבא", "שאול", "ביום", "שבעה", "ומודים", "חכמים", "לאבא", "שאול", "ביום", "שלשים", "דאמרינן", "מקצת", "היום", "ככולו"]
def cited6 (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((attribution6.drop 3).take 2 = ["כאבא", "שאול"]) else
  false

def attribution7 : List String := ["רבא", "אמר", "הלכה", "כאבא", "שאול", "ביום", "שלשים", "ואין", "הלכה", "כאבא", "שאול", "ביום", "שבעה", "ונהרדעי", "אמרי", "הלכה", "כאבא", "שאול", "בזו", "ובזו", "דאמר", "שמואל", "הלכה", "כדברי", "המיקל", "באבל"]
def cited7 (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((attribution7.drop 3).take 2 = ["כאבא", "שאול"]) else
  if p = «shmuel-(amora)» then decide ((attribution7.drop 21).take 1 = ["שמואל"]) else
  false

theorem shaul_threshold (d : Nat) :
    (reached Catalog.«abba-shaul» .seven d ∧ ¬ 8 ≤ d) ↔ d = 7 := by
  simp [reached, credits, Boundary.day]
  omega

theorem precise_division (b : Boundary) (d : Nat) :
    (cited7 «abba-shaul» = true ∧
     cited7 «shmuel-(amora)» = true) ∧
    ((reached Catalog.«abaye» b d ∧ ¬ reached Catalog.«rava» b d) ↔
      b = .seven ∧ d = 7) := by
  refine ⟨by decide, ?_⟩
  cases b <;> simp [reached, credits, Boundary.day, Catalog.«abaye», Catalog.«rava»,
    Catalog.«abba-shaul»] <;> omega

theorem thirty_agreement (d : Nat) :
    (cited6 «abba-shaul» = true) ∧
    ((reached Catalog.«abaye» .thirty d ∧ reached Catalog.«rava» .thirty d) ↔ 30 ≤ d) := by
  refine ⟨by decide, ?_⟩
  simp [reached, credits, Boundary.day]
  omega

/-- A count of the initial mourning days following a report. -/
def period (limit day : Nat) : Nat := if day ≤ limit then 7 else 1

def akiva (p : Person) (day days : Nat) : Prop :=
  p = Catalog.«rabbi-akiva» ∧ days = period 30 day

/-- The Sages impose the same period for a late report. -/
theorem sages_gap (day : Nat) :
    (¬ akiva Catalog.«rabbi-akiva» day 7) ↔ 30 < day := by
  simp [akiva, period]

def recent (p : Person) (day : Nat) : Prop :=
  p = Catalog.«rabbi-yochanan-b-napacha» ∧ day ≤ 30

theorem parallel (day : Nat) :
    (participant «rabbi-abahu» = true) ∧
    (recent Catalog.«rabbi-yochanan-b-napacha» day ↔
      akiva Catalog.«rabbi-akiva» day 7) := by
  refine ⟨by decide, ?_⟩
  simp [recent, akiva, period]

theorem twelve_month_gap (endOfYear day : Nat) :
    (participant «rabbi-abahu» = true) ∧
    ((day ≤ endOfYear ∧ ¬ recent Catalog.«rabbi-yochanan-b-napacha» day) ↔
      31 ≤ day ∧ day ≤ endOfYear) := by
  refine ⟨by decide, ?_⟩
  simp [recent]
  omega

/-- Competing times of assessment. We extrapolate from the crossing
case only to compare these two computations. -/
inductive Assessment
  | receipt | resumption
  deriving DecidableEq

def afterFestival (a : Assessment) (heard wait : Nat) : Nat :=
  period 30 (match a with
    | .receipt => heard
    | .resumption => heard + wait)

theorem crossing (heard wait : Nat) :
    (participant «yose-festival-news» = true ∧
     participant «idi-of-caesarea» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «mana-mourning-count» = true ∧
     participant «rebbi-eudaimon-b-tobi» = true ∧
     participant «ezekiel» = true ∧
     participant «rav-chisda» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «jeremiah» = true ∧
     abbahu16 «rabbi-abahu» = true) ∧
    (afterFestival .receipt heard wait ≠ afterFestival .resumption heard wait ↔
      heard ≤ 30 ∧ 30 < heard + wait) := by
  refine ⟨by decide, ?_⟩
  simp [afterFestival, period]
  grind

theorem first_delay (heard wait : Nat) (h : heard ≤ 30) :
    (participant «yose-festival-news» = true ∧
     participant «idi-of-caesarea» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «mana-mourning-count» = true ∧
     participant «rebbi-eudaimon-b-tobi» = true ∧
     participant «ezekiel» = true ∧
     participant «rav-chisda» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «jeremiah» = true ∧
     abbahu16 «rabbi-abahu» = true) ∧
    ((afterFestival .resumption heard wait = 7 ∧
      afterFestival .resumption heard (wait+1) = 1) ↔ wait = 30 - heard) := by
  refine ⟨by decide, ?_⟩
  simp [afterFestival, period]
  omega

/-- Only the case expressly reported in the Bavli. -/
def reported (p : Person) (heard wait days : Nat) : Prop :=
  p = Catalog.«rebbi-yose-b-rebbu-abun» ∧ heard ≤ 30 ∧ 30 < heard + wait ∧ days = 1

theorem yose_comparison (heard wait : Nat) :
    reported Catalog.«rebbi-yose-b-rebbu-abun» heard wait 1 ↔
      afterFestival .receipt heard wait = 7 ∧ afterFestival .resumption heard wait = 1 := by
  simp [reported, afterFestival, period]

theorem last_recent_day (wait : Nat) :
    reported Catalog.«rebbi-yose-b-rebbu-abun» 30 wait 1 ↔ 0 < wait := by
  simp [reported]

theorem six_day_difference (heard wait : Nat)
    (h : reported Catalog.«rebbi-yose-b-rebbu-abun» heard wait 1) :
    (participant «yose-festival-news» = true ∧
     participant «idi-of-caesarea» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «mana-mourning-count» = true ∧
     participant «rebbi-eudaimon-b-tobi» = true ∧
     participant «ezekiel» = true ∧
     participant «rav-chisda» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «jeremiah» = true ∧
     abbahu16 «rabbi-abahu» = true) ∧
    (afterFestival .receipt heard wait = afterFestival .resumption heard wait + 6) := by
  refine ⟨by decide, ?_⟩
  obtain ⟨h₁,h₂⟩ := (yose_comparison heard wait).mp h
  rw [h₁,h₂]

end Talmud.MoedKatan
