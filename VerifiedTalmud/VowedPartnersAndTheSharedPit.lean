import VerifiedTalmud.Catalog
/-! 39b:3–4. The first flag marks bathing, the second drawing only from one’s own share. Partners forbidden to benefit from each other may not enter to bathe. Drawing is permitted because each draws from his own share; the flag marks whether he draws his own share. -/
namespace Talmud.VowedPartnersAndTheSharedPit
open Catalog

def paragraph3 : List String := ["ואי", "אמרת", "בירא", "דשותפי", "הוא", "אמאי", "מותר", "והתנן", "השותפין", "שנדרו", "הנאה", "זה", "מזה", "אסורים", "ליכנס", "לחצר", "לרחוץ", "בבור"]
def paragraph4 : List String := ["לרחוץ", "ה\"נ", "והכא", "במאי", "עסקינן", "למלאות", "מר", "מדידיה", "קא", "ממלא", "ומר", "מדידיה", "קא", "ממלא"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayUse (bathe ownShare : Bool) : Bool := !bathe && ownShare

theorem textualCase  :
    ((words.drop 13).take 5 = ["אסורים", "ליכנס", "לחצר", "לרחוץ", "בבור"]) ∧
    (mayUse true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 24).take 8 = ["מר", "מדידיה", "קא", "ממלא", "ומר", "מדידיה", "קא", "ממלא"]) ∧
    (mayUse false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.VowedPartnersAndTheSharedPit
