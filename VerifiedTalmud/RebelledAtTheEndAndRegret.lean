import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 40b:3–4. The first flag marks a righteous life and the second a rebellion at its end. Reish Lakish answers the question why the person is not weighed as half sins and half merits: only one who regrets his earlier deeds loses them. The first flag marks the sin and the second the regret. -/
namespace Talmud.RebelledAtTheEndAndRegret
open Catalog

def paragraph3 : List String := ["ר\"ש", "בן", "יוחי", "אומר", "אפילו", "צדיק", "גמור", "כל", "ימיו", "ומרד", "באחרונה", "איבד", "את", "הראשונות", "שנאמר", "(יחזקאל", "לג,", "יב)", "צדקת", "הצדיק", "לא", "תצילנו", "ביום", "פשעו", "ואפילו", "רשע", "גמור", "כל", "ימיו", "ועשה", "תשובה", "באחרונה", "אין", "מזכירים", "לו", "שוב", "רשעו", "שנאמר", "(יחזקאל", "לג,", "יב)", "ורשעת", "הרשע", "לא", "יכשל", "בה", "ביום", "שובו", "מרשעו"]
def paragraph4 : List String := ["וניהוי", "כמחצה", "עונות", "ומחצה", "זכיות", "אמר", "ריש", "לקיש", "בתוהא", "על", "הראשונות"]

def words : List String := paragraph3 ++ paragraph4
abbrev keepsMerit (righteousLife rebelledAtEnd : Bool) := righteousLife && !rebelledAtEnd
abbrev losesAll (sinned regretsEarlier : Bool) := sinned && regretsEarlier

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 3 = ["בן", "יוחי", "אומר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 54).take 3 = ["אמר", "ריש", "לקיש"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ezekiel» then decide ((paragraph3.drop 15).take 4 = ["(יחזקאל", "לג,", "יב)", "צדקת"]) else
  false

theorem textualCase (r : Bool) :
    (participant «ezekiel» = true) ∧
    ((inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 10 = ["אפילו", "צדיק", "גמור", "כל", "ימיו", "ומרד", "באחרונה", "איבד", "את", "הראשונות"]) ∧
    (keepsMerit true true = false ∧ keepsMerit true false = true ∧ keepsMerit false r = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (g : Bool) :
    (participant «ezekiel» = true) ∧
    ((inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 54).take 6 = ["אמר", "ריש", "לקיש", "בתוהא", "על", "הראשונות"]) ∧
    (losesAll true false = false ∧ losesAll true true = true ∧ losesAll false g = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.RebelledAtTheEndAndRegret
