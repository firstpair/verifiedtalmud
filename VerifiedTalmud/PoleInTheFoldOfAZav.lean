import VerifiedTalmud.Catalog
/-! 43a:2–4. The first flag marks a pole in the zav’s own fold, the second that the zav moved the pure person by it. A pole in the pure person’s fold, moved by the zav, renders him impure; a pole in the zav’s fold does not. The verse speaks of moving in the language of touch, likening it to his hands: the first flag marks touch or movement, the second that it is from the outside of his body, as touch by his hands is. -/
namespace Talmud.PoleInTheFoldOfAZav
open Catalog

def paragraph2 : List String := ["אמר", "ר\"ל", "קנה", "בקומטו", "של", "זב", "והסיט", "בו", "את", "הטהור", "טהור", "קנה", "בקומטו", "של", "טהור", "והסיט", "בו", "את", "הזב", "טמא"]
def paragraph3 : List String := ["מאי", "טעמא", "דאמר", "קרא", "(ויקרא", "טו,", "יא)", "וכל", "אשר", "יגע", "בו", "הזב", "וידיו", "לא", "שטף", "במים", "זהו", "הסיטו", "של", "זב", "שלא", "מצינו", "לו", "טומאה", "בכל", "התורה", "כולה"]
def paragraph4 : List String := ["ואפקיה", "רחמנא", "בלשון", "נגיעה", "למימרא", "דהיסט", "ונגיעה", "כידיו", "מה", "התם", "מאבראי", "אף", "הכא", "מאבראי"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev movedOneImpure (poleInZavFold zavMovedIt : Bool) := !poleInZavFold && zavMovedIt
abbrev impartsLikeHands (touchOrMove exterior : Bool) := touchOrMove && exterior

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["אמר", "ר\"ל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 9 = ["קנה", "בקומטו", "של", "זב", "והסיט", "בו", "את", "הטהור", "טהור"]) ∧
    (movedOneImpure true m = false ∧ movedOneImpure false true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 55).take 6 = ["מה", "התם", "מאבראי", "אף", "הכא", "מאבראי"]) ∧
    (impartsLikeHands true true = true ∧ impartsLikeHands t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.PoleInTheFoldOfAZav
