import VerifiedTalmud.Catalog
/-! 25a:22–25. A true flag selects Mar Zutra and a false flag Ameimar, whose view Rava adopts. The flag marks urine still moist enough to wet the hand. The Gemara debates how the first tanna differs. -/
namespace Talmud.DriedExcrementAndUrine
open Catalog

def paragraph22 : List String := ["מאי", "הוי", "עלה", "אתמר", "צואה", "כחרס", "אמימר", "אמר", "אסורה", "ומר", "זוטרא", "אמר", "מותרת", "אמר", "רבא", "הלכתא", "צואה", "כחרס", "אסורה", "ומי", "רגלים", "כל", "זמן", "שמטפיחין"]
def paragraph23 : List String := ["מיתיבי", "מי", "רגלים", "כל", "זמן", "שמטפיחין", "אסורין", "נבלעו", "או", "יבשו", "מותרים", "מאי", "לאו", "נבלעו", "דומיא", "דיבשו", "מה", "יבשו", "דאין", "רשומן", "ניכר", "אף", "נבלעו", "דאין", "רשומן", "ניכר", "הא", "רשומן", "ניכר", "אסור", "אע\"ג", "דאין", "מטפיחין"]
def paragraph24 : List String := ["ולטעמיך", "אימא", "רישא", "כל", "זמן", "שמטפיחין", "הוא", "דאסור", "הא", "רשומן", "ניכר", "שרי", "אלא", "מהא", "ליכא", "למשמע", "מינה"]
def paragraph25 : List String := ["לימא", "כתנאי", "כלי", "שנשפכו", "ממנו", "מי", "רגלים", "אסור", "לקרות", "ק\"ש", "כנגדו", "ומי", "רגלים", "עצמן", "שנשפכו", "נבלעו", "מותר", "לא", "נבלעו", "אסור", "ר'", "יוסי", "אומר", "כל", "זמן", "שמטפיחין"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24 ++ paragraph25
abbrev permitted (zutra : Bool) := zutra
abbrev urineForbidden (moistens : Bool) := moistens

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 6).take 1 = ["אמימר"]) else
  if p = «mar-zutra» then decide ((words.drop 10).take 1 = ["זוטרא"]) else
  if p = «rava» then decide ((words.drop 14).take 1 = ["רבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 95).take 1 = ["יוסי"]) else
  false

theorem textualCase (z : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 9 = ["צואה", "כחרס", "אמימר", "אמר", "אסורה", "ומר", "זוטרא", "אמר", "מותרת"]) ∧
    (permitted z = true ↔ z = true) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

theorem consequence (m : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 21).take 3 = ["כל", "זמן", "שמטפיחין"]) ∧
    (urineForbidden m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.DriedExcrementAndUrine
