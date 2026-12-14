import VerifiedTalmud.Catalog
/-! 26a:17–18. The second flag is an oath that turns out false; the first is the swearer’s certainty that it was true. Rav Kahana, the other student, is not identified among his namesakes. His heart compelled him: he was sure of his words, so the oath is one made under compulsion. -/
namespace Talmud.YourHeartCompelledYou
open Catalog

def paragraph17 : List String := ["כדרב", "כהנא", "ורב", "אסי", "כי", "הוו", "קיימי", "מקמי", "דרב", "מר", "אמר", "שבועתא", "דהכי", "אמר", "רב", "ומר", "אמר", "שבועתא", "דהכי", "אמר", "רב", "כי", "אתו", "לקמיה", "דרב", "אמר", "כחד", "מינייהו", "אמר", "ליה", "אידך", "ואנא", "בשיקרא", "אישתבעי"]
def paragraph18 : List String := ["אמר", "ליה", "לבך", "אנסך"]

def words : List String := paragraph17 ++ paragraph18
abbrev falseOathLiable (believedTrue contradictsFact : Bool) := contradictsFact && !believedTrue

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 2).take 2 = ["ורב", "אסי"]) else
  if p = «rav» then decide ((words.drop 8).take 1 = ["דרב"]) else
  false

theorem textualCase  :
    (inPassage «rav-assi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 31).take 3 = ["ואנא", "בשיקרא", "אישתבעי"]) ∧
    (falseOathLiable false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav-assi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 36).take 2 = ["לבך", "אנסך"]) ∧
    (falseOathLiable true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.YourHeartCompelledYou
