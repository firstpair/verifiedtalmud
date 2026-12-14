import VerifiedTalmud.Catalog
/-! 65a:12–14. The flags mark that the object is hard, that it carries rust and that it bears an engraved image. A sela coin has all three, which is why the mishna names it. A shard is hard, a silver plate rusts, an unminted coin can be engraved, yet each was rejected; Abaye concludes that all three qualities together heal, so missing any one fails. -/
namespace Talmud.SelaCoinHealsOnlyWithAllThree
open Catalog

def paragraph12 : List String := ["מתני׳", "יוצאה", "בסלע", "שעל", "הצינית", "הבנות", "קטנות", "יוצאות", "בחוטין", "ואפי'", "בקיסמין", "שבאזניהם", "ערביות", "יוצאות", "רעולות", "ומדיות", "פרופות", "וכל", "אדם", "אלא", "שדברו", "חכמים", "בהוה", "פורפת", "על", "האבן", "ועל", "האגוז", "ועל", "המטבע", "ובלבד", "שלא", "תפרוף", "לכתחלה", "בשבת:"]
def paragraph13 : List String := ["גמ׳", "מאי", "צינית", "בת", "ארעא"]
def paragraph14 : List String := ["ומאי", "שנא", "סלע", "אילימא", "כל", "מידי", "דאקושא", "מעלי", "לה", "ליעבד", "לה", "חספא", "אלא", "משום", "שוכתא", "ליעבד", "לה", "טסא", "אלא", "משום", "צורתא", "ליעבד", "לה", "פולסא", "אמר", "אביי", "שמע", "מינה", "כולהו", "מעלין", "לה:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev heals (hard rusty engraved : Bool) : Bool := hard && rusty && engraved

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 64).take 4 = ["אמר", "אביי", "שמע", "מינה"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 4 = ["יוצאה", "בסלע", "שעל", "הצינית"]) ∧
    (heals true true true = true ∧ heals true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h r i : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 64).take 6 = ["אמר", "אביי", "שמע", "מינה", "כולהו", "מעלין"]) ∧
    (heals h r false = false ∧ heals h false i = false ∧ heals false r i = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> cases i <;> decide

end Talmud.SelaCoinHealsOnlyWithAllThree
