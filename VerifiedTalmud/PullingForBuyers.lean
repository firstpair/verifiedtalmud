import VerifiedTalmud.Catalog
/-! 49b:3–4. A true flag marks goods lying in an upper room that belongs to the buyer. The first flag separates seller from buyer. The rule is the same for both. -/
namespace Talmud.PullingForBuyers
open Catalog

def paragraph3 : List String := ["פשיטא", "אמר", "רבא", "הכא", "במאי", "עסקינן", "כגון", "שהיתה", "עלייה", "של", "לוקח", "מושכרת", "ביד", "מוכר", "טעמא", "מאי", "תקינו", "רבנן", "משיכה", "גזירה", "שמא", "יאמר", "לו", "נשרפו", "חיטיך", "בעלייה", "הכא", "ברשותיה", "דלוקח", "נינהו", "אי", "נפלה", "דליקה", "באונס", "איהו", "טרח", "ומייתי", "לה"]
def paragraph4 : List String := ["ההוא", "גברא", "דיהיב", "זוזי", "אחמרא", "לסוף", "שמע", "דקא", "בעי", "למנסביה", "דבי", "פרזק", "רופילא", "אמר", "ליה", "הב", "לי", "זוזי", "לא", "בעינא", "חמרא", "אתא", "לקמיה", "דרב", "חסדא", "אמר", "ליה", "כדרך", "שתיקנו", "משיכה", "במוכרין", "כך", "תיקנו", "משיכה", "בלקוחות:"]

def words : List String := paragraph3 ++ paragraph4
abbrev pullingNeeded (inBuyersDomain : Bool) := !inBuyersDomain
abbrev mayRetract (isSeller pulled : Bool) := !pulled

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 3 = ["אמר", "רבא", "הכא"]) else
  if p = «rav-chisda» then decide ((words.drop 61).take 2 = ["דרב", "חסדא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 20).take 6 = ["שמא", "יאמר", "לו", "נשרפו", "חיטיך", "בעלייה"]) ∧
    (pullingNeeded d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 69).take 4 = ["כך", "תיקנו", "משיכה", "בלקוחות:"]) ∧
    (mayRetract s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PullingForBuyers
