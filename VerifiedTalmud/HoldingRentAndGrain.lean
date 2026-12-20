import VerifiedTalmud.Catalog
/-! 105b:1, 105b:2. For Shmuel divide the extra month into two equal units. In the possession explanation the tenant keeps the elapsed share and the landlord the remainder. The same words permit different results at the two endpoints. Take the sale stated both by the kor and at one sela per sea. Below thirty, each new delivery adds one protected unit by possession. -/
namespace Talmud.HoldingRentAndGrain
open Catalog

def paragraph1 : List String := ["אלא", "לעולם", "זו", "ולא", "סבירא", "ליה", "והתם", "טעמא", "מאי", "משום", "דתפיס"]
def paragraph2 : List String := ["הכא", "נמי", "הא", "תפיס"]
def context105ap8 : List String := ["ומי", "סבירא", "ליה", "והאמר", "שמואל", "בבא", "באמצע", "החדש", "עסקינן", "אבל", "בא", "בתחלת", "החדש", "כולו", "למשכיר", "בסוף", "החדש", "כולו", "לשוכר"]
def context105ap5 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "זו", "דברי", "בן", "ננס", "אבל", "חכמים", "אומרים", "הלך", "אחר", "פחות", "שבלשונות"]
def context105ap7 : List String := ["כור", "בשלשים", "סאה", "בסלע", "אני", "מוכר", "לך", "ראשון", "ראשון", "קנה", "אלא", "זו", "וסבירא", "ליה"]
def words : List String := paragraph1 ++ paragraph2

def securedUnits (delivered total : Nat) := min delivered total

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context105ap8.drop 3).take 2 = ["והאמר", "שמואל"]) else
  if p = «rabbi-shimon-b-nannas» then decide ((context105ap5.drop 5).take 4 = ["זו", "דברי", "בן", "ננס"]) else
  false

theorem month (elapsed : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 0).take 11 = ["אלא", "לעולם", "זו", "ולא", "סבירא", "ליה", "והתם", "טעמא", "מאי", "משום", "דתפיס"]) ∧
    (elapsed ≤ 2 → securedUnits elapsed 2 + (2-elapsed) = 2 ∧ securedUnits 0 2 ≠ securedUnits 2 2) := by
  refine ⟨by decide, ?_⟩
  unfold securedUnits
  omega

theorem delivery (n : Nat) :
    ((context105ap7.drop 7).take 3 = ["ראשון", "ראשון", "קנה"] ∧
     (words.drop 11).take 4 = ["הכא", "נמי", "הא", "תפיס"]) ∧
    (n < 30 → securedUnits (n+1) 30 = securedUnits n 30 + 1) := by
  refine ⟨by decide, ?_⟩
  unfold securedUnits
  omega

end Talmud.HoldingRentAndGrain
