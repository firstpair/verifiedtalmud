import VerifiedTalmud.Catalog
/-! 4:3:5. Rabbi Yoḥanan’s proof uses yesterday and today. If these are successive days, no third day can intervene between the two absences. Any interpretation separating the two meals by a whole interval of more than one day contradicts the consecutive-day premise, independently of the starting date. -/
namespace Talmud.YesterdayAndTodayAtTable
open Catalog

def words : List String := ["קִרְיָיא", "מְסַיֵיעַ", "לְרִבִּי", "יוֹחָנָן", "וַיְהִי", "מִמָּחֳרַת", "הַחוֹדֶשׁ", "הַשֵּׁינִי.", "אִין", "תִּימַר.", "תְּרֵין", "יַרְחִין", "הֲווֹן.", "וְהָא", "כְתִיב", "מַדּוּעַ", "לֹא", "בָא", "בֶן", "יִשַׁי", "גַּם", "תְּמוֹל", "גַּם", "הַיּוֹם", "אֶל", "הַלָּחֶם.", "אָמַר", "רִבִּי", "חִיָיא", "בַּר", "בָּא.", "רִבִּי", "יוֹחָנָן", "מְפַקֵּד", "לִכְנִישְׁתָּא", "דִכוּפְרָא.", "סַבּוֹן", "מֵיעוֹל", "עַד", "דּוּ", "אִימָמָא", "וְאַתּוּן", "אָמְרִין", "זְמַנּוֹ", "וְעִיבּוּרוֹ."]

def consecutive (first second : Nat) := second = first + 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «king-david» then decide ((words.drop 18).take 2 = ["בֶן", "יִשַׁי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 27).take 4 = ["רִבִּי", "חִיָיא", "בַּר", "בָּא."]) else
  false

theorem textualCase (f s x : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «king-david» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 15).take 11 = ["מַדּוּעַ", "לֹא", "בָא", "בֶן", "יִשַׁי", "גַּם", "תְּמוֹל", "גַּם", "הַיּוֹם", "אֶל", "הַלָּחֶם."]) ∧
    (consecutive f s → ¬ (f < x ∧ x < s)) := by
  refine ⟨by decide, ?_⟩
  unfold consecutive
  omega

theorem consequence (f n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «king-david» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 8).take 5 = ["אִין", "תִּימַר.", "תְּרֵין", "יַרְחִין", "הֲווֹן."] ∧
     (words.drop 20).take 4 = ["גַּם", "תְּמוֹל", "גַּם", "הַיּוֹם"]) ∧
    (1 < n → ¬consecutive f (f+n)) := by
  refine ⟨by decide, ?_⟩
  unfold consecutive
  omega

end Talmud.YesterdayAndTodayAtTable
