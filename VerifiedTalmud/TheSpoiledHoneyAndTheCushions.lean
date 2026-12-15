import VerifiedTalmud.Catalog
/-! 154b:8–9. Track the separate objections in Rabban Gamliel’s incident. Spoilage bears on ordinary handling. The discussion raises breakage and disabling the cushions through soiling. Restrict this test to those objections before considering animal suffering. -/
namespace Talmud.TheSpoiledHoneyAndTheCushions
open Catalog

def paragraph8 : List String := ["חמורו", "של", "רבן", "גמליאל", "היתה", "טעונה", "דבש", "ולא", "רצה", "לפורקה", "עד", "מוצאי", "שבת", "למוצאי", "שבת", "מתה", "והאנן", "תנן", "נוטל", "כלים", "הניטלין", "כשהדביש", "הדביש", "למאי", "חזי", "לכתיתא", "דגמלי"]
def paragraph9 : List String := ["ויתיר", "חבלים", "ויפלו", "שקין", "מיצטרו", "זיקי", "ויביא", "כרים", "וכסתות", "ויניח", "תחתיהן", "מטנפי", "וקמבטל", "כלי", "מהיכנו", "והאיכא", "צער", "בעלי", "חיים", "קסבר", "צער", "בעלי", "חיים", "דרבנן"]

def words : List String := paragraph8 ++ paragraph9
inductive Proposal where | direct | drop | cushion deriving DecidableEq
abbrev blocked (spoiled breakage soiling : Bool) : Proposal → Bool | .direct => spoiled | .drop => breakage | .cushion => soiling

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 2).take 2 = ["רבן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 7 = ["חמורו", "של", "רבן", "גמליאל", "היתה", "טעונה", "דבש"] ∧
     (words.drop 21).take 1 = ["כשהדביש"]) ∧
    (blocked true false false .direct = true ∧ blocked true false false .drop = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Proposal) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 31).take 2 = ["מיצטרו", "זיקי"] ∧
     (words.drop 38).take 4 = ["מטנפי", "וקמבטל", "כלי", "מהיכנו"]) ∧
    (blocked true true true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheSpoiledHoneyAndTheCushions
