import VerifiedTalmud.Catalog
/-! 77b:1–2. The Gemara contrasts the bare conditional with the additional conjunction introducing the second warning. The proposed order places taking first. The actual text puts affliction before taking, retaining the conjunction in the second clause. -/
namespace Talmud.ConjunctionAndOrderInLabansWarning
open Catalog

def paragraph1 : List String := ["אם", "תענה", "מתשמיש", "ואם", "תקח", "מצרות", "ואימא", "אידי", "ואידי", "מצרות", "מי", "כתיב", "אם", "תקח", "ואם", "תקח", "כתיב"]
def paragraph2 : List String := ["ואימא", "אידי", "ואידי", "מצרות", "חד", "לצרות", "דידיה", "וחד", "לצרות", "דאתיין", "ליה", "מעלמא", "דומיא", "דאם", "תקח", "מי", "כתיב", "אם", "תקח", "ואם", "תענה", "אם", "תענה", "ואם", "תקח", "כתיב"]

def words : List String := paragraph1 ++ paragraph2
abbrev proposed342 := (paragraph2.drop 17).take 4
abbrev actual342 := (paragraph2.drop 21).take 4

theorem textualCase  :
    ((words.drop 10).take 7 = ["מי", "כתיב", "אם", "תקח", "ואם", "תקח", "כתיב"]) ∧
    (paragraph1.drop 12 = ["אם","תקח","ואם","תקח","כתיב"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 11 = ["מי", "כתיב", "אם", "תקח", "ואם", "תענה", "אם", "תענה", "ואם", "תקח", "כתיב"]) ∧
    (proposed342 = ["אם","תקח","ואם","תענה"] ∧ actual342 = ["אם","תענה","ואם","תקח"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConjunctionAndOrderInLabansWarning
