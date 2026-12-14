import VerifiedTalmud.Catalog
/-! 90b:9–10. Read an exaggeration as a stated figure above the actual one. The Mishnah’s figure is three hundred kor. Count the heap of ashes and the golden cup. -/
namespace Talmud.RavaCallsExaggeration
open Catalog

def paragraph9 : List String := ["תנן", "התם", "תפוח", "היה", "באמצע", "המזבח", "פעמים", "היה", "עליו", "כשלש", "מאות", "כור", "אמר", "רבא", "גוזמא"]
def paragraph10 : List String := ["השקו", "את", "התמיד", "בכוס", "של", "זהב", "אמר", "רבא", "גוזמא"]

def words : List String := paragraph9 ++ paragraph10


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 13).take 1 = ["רבא"]) else
  false

theorem textualCase (stated actual : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 6 = ["כשלש", "מאות", "כור", "אמר", "רבא", "גוזמא"]) ∧
    (stated = 300 → actual < stated → actual ≤ 299) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 9 = ["השקו", "את", "התמיד", "בכוס", "של", "זהב", "אמר", "רבא", "גוזמא"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RavaCallsExaggeration
