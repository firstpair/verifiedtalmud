import VerifiedTalmud.Catalog
/-! 3:3:2. Assume otherwise valid slaughter. Separate a proved defect from the possibility raised by the question. Count limbs of meat left with the hide and test the presence of at least one. -/
namespace Talmud.AbbaAndTheMissingIntestines
open Catalog

def words : List String := ["הלכה:", "רִבִּי", "בָּא", "בְשֵׁם", "רַבָּנִן", "דְּתַמָּן.", "שְׁחָטָהּ", "וְאָכְלוּ", "זְאֵיבִים", "בְּנֵי", "מֵיעֵיהָ", "כְשֵׁירָה.", "שֶׁחֶזְקַת", "בְּנֵי", "מֵעַיִים", "לַכּוֹשֶׁר.", "וְחָשׁ", "לוֹמַר.", "שֶׁמָּא", "נִיקְבוּ.", "חֶזְקַת", "בְּנֵי", "מֵיעַיִם", "כְּשֵׁירִין.", "תַּנֵּי.", "אֲבָל", "מֵבִיאָהּ", "הוּא", "עַל", "גַּב", "עוֹרָהּ.", "כֵּיצַד", "הוּא", "עוֹשֶׂה.", "מְשַׁיֵיר", "מִמֶּנָּה", "אֵבֶר", "אֶחָד", "וּמֵבִיאוֹ", "עִמּוֹ."]

abbrev presumed (lost provenDefect : Bool) := lost && !provenDefect
abbrev accompanied (limbs : Nat) := 1 ≤ limbs

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 1).take 2 = ["רִבִּי", "בָּא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 1).take 5 = ["רִבִּי", "בָּא", "בְשֵׁם", "רַבָּנִן", "דְּתַמָּן."] ∧
     (words.drop 6).take 6 = ["שְׁחָטָהּ", "וְאָכְלוּ", "זְאֵיבִים", "בְּנֵי", "מֵיעֵיהָ", "כְשֵׁירָה."] ∧
     (words.drop 18).take 2 = ["שֶׁמָּא", "נִיקְבוּ."]) ∧
    (presumed true d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 34).take 6 = ["מְשַׁיֵיר", "מִמֶּנָּה", "אֵבֶר", "אֶחָד", "וּמֵבִיאוֹ", "עִמּוֹ."]) ∧
    (¬ accompanied 0 ∧ accompanied (n + 1)) := by
  refine ⟨by decide, ?_⟩
  unfold accompanied
  omega

end Talmud.AbbaAndTheMissingIntestines
