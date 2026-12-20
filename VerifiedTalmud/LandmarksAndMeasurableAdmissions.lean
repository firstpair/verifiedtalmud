import VerifiedTalmud.Catalog
/-! 6:7:1. Use absence of a specified quantity for the reply about what was left. Require a strict positive partial admission. The house and wallet give no comparable number for this reply. Assume the ledge and the window identify comparable quantities in the same scale. Abba bar Mamal proposes counting sections of the lamp in Ḥanina’s example. Both measurements allow a common rescaling. -/
namespace Talmud.LandmarksAndMeasurableAdmissions
open Catalog

def words : List String := ["משנה:", "אֵין", "נִשְׁבָּעִין", "אֶלָּא", "עַל", "דָּבָר", "שֶׁבַּמִּידָּה", "וְשֶׁבַּמִּשְׁקָל", "וְשֶׁבַּמִּינְיָין.", "כֵּיצַד", "בַּיִת", "מָלֵא", "מָסַרְתִּי", "לְךָ", "וְכִיס", "מָלֵא", "מָסַרְתִּי", "לְךָ", "וְהַלָּה", "אוֹמֵר", "אֵינִי", "יוֹדֵעַ", "אֶלָּא", "מַה", "שֶּׁהִינַּחְתָּ", "אַתָּה", "נוֹטֵל", "פָּטוּר.", "זֶה", "אוֹמֵר", "עַד", "הַזִּיז", "וְזֶה", "אוֹמֵר", "עַד", "הַחַלּוֹן", "חַיָיב:"]
def context6s7p2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "חֲנִינָה.", "זֶה", "אוֹמֵר.", "מְנוֹרָה", "גְדוּלָה.", "וְזֶה", "אוֹמֵר.", "מְנוֹרָה", "קְטַנָּה.", "חַיָיב.", "דִּתְנָן.", "אֵין", "נִשְׁבָּעִין", "אֶלָּא", "עַל", "דָּבָר", "שֶׁבַּמִּידָּה", "וְשֶׁבַּמִּשְׁקָל", "וְשֶׁבַּמִּינְיָין.", "אָמַר", "רִבִּי", "בָּא", "בַּר", "מָמָל.", "תִּיפְתָּר", "בִּמְנוֹרָה", "שֶׁלְּחוּלְיוֹת.", "זֶה", "אוֹמֵר.", "אֵזוֹר", "גָּדוֹל.", "וְזֶה", "אוֹמֵר.", "קָטוֹן.", "תַּנֵּי", "רִבִּי", "חִיָּא", "וְלָא", "יָדְעִין", "מַה", "תַנֵּי.", "אִין", "תֵּימַר", "חַיָיב.", "מַתְנִיתָא", "פְלִיגָא.", "דִּתְנָן.", "אֵין", "נִשְׁבָּעִין", "אֶלָּא", "עַל", "דָּבָר", "שֶׁבַּמִּידָּה", "וְשֶׁבַּמִּשְׁקָל", "וְשֶׁבַּמִּינְיָין.", "אִין", "תֵּימַר", "פָּטוּר.", "מַתְנִיתָא", "פְלִיגָא.", "דִּתְנָן.", "זֶה", "אוֹמֵר.", "גָּדוֹל.", "וְזֶה", "אוֹמֵר.", "קָטוֹן.", "יִישָּׁבַע", "הַמּוֹכֵר", "שֶׁהַקָּטָן", "מָכָר.", "זֶה", "אוֹמֵר.", "אֵינִי", "יוֹדֵעַ.", "וְזֶה", "אוֹמֵר.", "אֵינִי", "יוֹדֵעַ.", "יַחֲלוֹקוּ."]


def qualifies (claim answer : Option Nat) : Prop :=
  match claim, answer with
  | some c, some a => 0 < a ∧ a < c
  | _, _ => False

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((context6s7p2.drop 1).take 3 = ["אָמַר", "רִבִּי", "חֲנִינָה."]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((context6s7p2.drop 22).take 5 = ["אָמַר", "רִבִּי", "בָּא", "בַּר", "מָמָל."]) else
  false

theorem indeterminate (n a : Nat) :
    ((words.drop 1).take 8 = ["אֵין", "נִשְׁבָּעִין", "אֶלָּא", "עַל", "דָּבָר", "שֶׁבַּמִּידָּה", "וְשֶׁבַּמִּשְׁקָל", "וְשֶׁבַּמִּינְיָין."] ∧
     (words.drop 20).take 8 = ["אֵינִי", "יוֹדֵעַ", "אֶלָּא", "מַה", "שֶּׁהִינַּחְתָּ", "אַתָּה", "נוֹטֵל", "פָּטוּר."]) ∧
    (¬qualifies (some n) none ∧ ¬qualifies none (some n) ∧ (qualifies (some n) (some a) → 2 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  simp [qualifies] <;> omega

theorem orderedScale (a c : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (context6s7p2.drop 27).take 3 = ["תִּיפְתָּר", "בִּמְנוֹרָה", "שֶׁלְּחוּלְיוֹת."] ∧
     (words.drop 28).take 9 = ["זֶה", "אוֹמֵר", "עַד", "הַזִּיז", "וְזֶה", "אוֹמֵר", "עַד", "הַחַלּוֹן", "חַיָיב:"]) ∧
    (qualifies (some (2*c)) (some (2*a)) ↔ qualifies (some c) (some a)) := by
  refine ⟨by decide, ?_⟩
  unfold qualifies
  omega

end Talmud.LandmarksAndMeasurableAdmissions
