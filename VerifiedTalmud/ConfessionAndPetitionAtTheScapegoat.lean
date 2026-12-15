import VerifiedTalmud.Catalog
/-! 66a:10. Pair the corresponding terms in their recited order, keeping inflection and prefixes. Count distinct terms in each sequence and retain the attribution of the subsequent verse. -/
namespace Talmud.ConfessionAndPetitionAtTheScapegoat
open Catalog

def words : List String := ["מתני׳", "בא", "לו", "אצל", "שעיר", "המשתלח", "וסומך", "שתי", "ידיו", "עליו", "ומתודה", "וכך", "היה", "אומר", "אנא", "השם", "חטאו", "עוו", "פשעו", "לפניך", "עמך", "בית", "ישראל", "אנא", "השם", "כפר", "נא", "לחטאים", "ולעונות", "ולפשעים", "שחטאו", "ושעוו", "ושפשעו", "לפניך", "עמך", "בית", "ישראל", "ככתוב", "בתורת", "משה", "עבדך", "לאמר", "(ויקרא", "טז,", "ל)", "כי", "ביום", "הזה", "יכפר", "עליכם", "לטהר", "אתכם", "מכל", "חטאתיכם", "לפני", "ה'", "תטהרו"]

abbrev attributed := «moses»
abbrev confession := (words.drop 16).take 3
abbrev petition := (words.drop 27).take 3

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 39).take 1 = ["משה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 16).take 3 = ["חטאו", "עוו", "פשעו"] ∧
     (words.drop 27).take 3 = ["לחטאים", "ולעונות", "ולפשעים"]) ∧
    (confession.zip petition = [("חטאו","לחטאים"),("עוו","ולעונות"),("פשעו","ולפשעים")]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «moses» = true ∧
     (words.drop 30).take 7 = ["שחטאו", "ושעוו", "ושפשעו", "לפניך", "עמך", "בית", "ישראל"] ∧
     (words.drop 37).take 4 = ["ככתוב", "בתורת", "משה", "עבדך"]) ∧
    (attributed = «moses» ∧ confession.Nodup ∧ petition.Nodup ∧ confession.length = 3 ∧ petition.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConfessionAndPetitionAtTheScapegoat
