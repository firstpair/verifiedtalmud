import VerifiedTalmud.Catalog
/-! 21b:2–3. The flags mark that the Temple stands and that gentiles have entered the Sanctuary. The trees bore fruit in season until gentiles entered; then they withered. Rav Oshaya, who reports this, is left unnamed because the catalog has both rabbi-oshaya (with “Rav Oshaya” as an alias) and rav-hoshaya. The flags mark that the event is a miracle and that it is permanent. The tanna counts only miracles that are not permanent, which also explains the omission of the Ark and the cherubs. -/
namespace Talmud.SolomonsGoldenTrees
open Catalog

def paragraph2 : List String := ["ותו", "ליכא", "והאמר", "רב", "אושעיא", "בשעה", "שבנה", "שלמה", "בית", "המקדש", "נטע", "בו", "כל", "מיני", "מגדים", "של", "זהב", "והיו", "מוציאין", "פירותיהן", "בזמנן", "וכשהרוח", "מנשבת", "בהן", "נושרין", "שנא'", "(תהלים", "עב,", "טז)", "ירעש", "כלבנון", "פריו", "וכשנכנסו", "נכרים", "להיכל", "יבש", "שנאמר", "(נחום", "א,", "ד)", "ופרח", "לבנון", "אומלל", "ועתיד", "הקב\"ה", "להחזירן", "שנאמר", "(ישעיהו", "לה,", "ב)", "פרוח", "תפרח", "ותגל", "אף", "גילת", "ורנן", "כבוד", "הלבנון", "נתן", "לה"]
def paragraph3 : List String := ["ניסי", "דקביעי", "לא", "קא", "חשיב", "השתא", "דאתית", "להכי", "ארון", "וכרובים", "נמי", "ניסי", "דקביעי", "נינהו"]

def words : List String := paragraph2 ++ paragraph3
abbrev goldenTreesBear (templeStands gentilesEntered : Bool) : Bool := templeStands && !gentilesEntered
abbrev countedMiracle (miracle permanent : Bool) : Bool := miracle && !permanent

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 7).take 1 = ["שלמה"]) else
  false

theorem textualCase (s e : Bool) :
    (inPassage «king-solomon» = true ∧
     (words.drop 32).take 4 = ["וכשנכנסו", "נכרים", "להיכל", "יבש"]) ∧
    (goldenTreesBear s e = true ↔ s = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

theorem consequence (m p : Bool) :
    (inPassage «king-solomon» = true ∧
     (words.drop 60).take 5 = ["ניסי", "דקביעי", "לא", "קא", "חשיב"]) ∧
    (countedMiracle m p = true ↔ m = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

end Talmud.SolomonsGoldenTrees
