import VerifiedTalmud.Catalog
/-! 88a:6–7. The pair represents orientation toward each text, leaving all other validity requirements fixed. The transverse direction models the comparison to a crossbar. -/
namespace Talmud.ThePerpendicularSignaturesBetweenTwoDocuments
open Catalog

def paragraph6 : List String := ["אלא", "הא", "דקתני", "הקיף", "ראשו", "של", "זה", "בצד", "ראשו", "של", "זה", "והעדים", "באמצע", "שניהם", "פסולין", "וליחזי", "הי", "מינייהו", "כלפי", "כתב", "וליתכשר"]
def paragraph7 : List String := ["התם", "דרמי", "ליה", "כעיברא"]

def words : List String := paragraph6 ++ paragraph7
inductive Direction58 where | up | down | across deriving DecidableEq
open Direction58
abbrev candidates58 (d : Direction58) := (decide (d = up),decide (d = down))

theorem textualCase (d : Direction58) :
    ((words.drop 3).take 10 = ["הקיף", "ראשו", "של", "זה", "בצד", "ראשו", "של", "זה", "והעדים", "באמצע"] ∧
     (words.drop 15).take 6 = ["וליחזי", "הי", "מינייהו", "כלפי", "כתב", "וליתכשר"]) ∧
    (candidates58 d ≠ (true,true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Direction58) :
    ((words.drop 21).take 4 = ["התם", "דרמי", "ליה", "כעיברא"]) ∧
    (candidates58 d = (false,false) ↔ d = across) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ThePerpendicularSignaturesBetweenTwoDocuments
