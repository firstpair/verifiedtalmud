import VerifiedTalmud.Catalog
/-! 33a:13–14. The first flag marks the view that payment of half the damage is monetary restitution rather than a fine, the second that the case is half damage caused by pebbles. On the first view the witnesses deny testimony about money and are liable whatever the case. The flags are as before. For the view that half damage is a fine, the mishna speaks of half damage caused by pebbles, which is known by tradition to be monetary; otherwise the witnesses would not be liable. -/
namespace Talmud.WitnessesToHalfDamage
open Catalog

def paragraph13 : List String := ["תא", "שמע", "משביע", "אני", "עליכם", "אם", "לא", "תבואו", "ותעידוני", "שיש", "לי", "ביד", "פלוני", "נזק", "וחצי", "נזק", "והא", "חצי", "נזק", "קנסא", "הוא", "כמ\"ד", "פלגא", "נזקא", "ממונא"]
def paragraph14 : List String := ["הניחא", "למ\"ד", "פלגא", "נזקא", "ממונא", "אלא", "למ\"ד", "קנסא", "מאי", "איכא", "למימר", "בחצי", "נזק", "צרורות", "דהלכתא", "גמירי", "לה", "דממונא", "הוא"]

def words : List String := paragraph13 ++ paragraph14
abbrev witnessesLiable (halfDamageIsMoney pebbles : Bool) : Bool := halfDamageIsMoney || pebbles

theorem textualCase (p : Bool) :
    ((words.drop 22).take 3 = ["פלגא", "נזקא", "ממונא"]) ∧
    (witnessesLiable true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 36).take 8 = ["בחצי", "נזק", "צרורות", "דהלכתא", "גמירי", "לה", "דממונא", "הוא"]) ∧
    (witnessesLiable false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WitnessesToHalfDamage
