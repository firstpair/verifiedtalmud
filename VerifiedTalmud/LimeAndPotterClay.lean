import VerifiedTalmud.Catalog
/-! 74a:13–14. The flags mark black clay and lumps already made. Black clay is common, so one supplier can get it from another. -/
namespace Talmud.LimeAndPotterClay
open Catalog

def paragraph13 : List String := ["ועל", "הסיד", "משישקענו", "בכבשן:", "והא", "מחוסר", "מקלה", "ואפוקי", "ומידק", "באתרא", "דההוא", "דזבין", "ההוא", "דייק", "ולשמואל", "דאמר", "בידי", "אדם", "אפי'", "מאה", "פוסק", "למה", "לי", "משישקענו", "בכבשן", "אימא", "משראוי", "לשקעו", "בכבשן:"]
def paragraph14 : List String := ["ועל", "הביצים", "של", "יוצר:", "תנו", "רבנן", "אין", "פוסקים", "על", "הביצים", "של", "יוצר", "עד", "שיעשו", "דברי", "ר'", "מאיר", "אמר", "רבי", "יוסי", "בד\"א", "בעפר", "לבן", "אבל", "בעפר", "שחור", "כגון", "כפר", "חנניא", "וחברותיה", "כפר", "שיחין", "וחברותיה", "פוסקין", "אע\"פ", "שאין", "לזה", "יש", "לזה"]

def words : List String := paragraph13 ++ paragraph14
abbrev mayFix (blackClay made : Bool) := blackClay || made

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 14).take 1 = ["ולשמואל"]) else
  if p = «rabbi-meir» then decide ((words.drop 45).take 1 = ["מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 48).take 1 = ["יוסי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 35).take 8 = ["אין", "פוסקים", "על", "הביצים", "של", "יוצר", "עד", "שיעשו"]) ∧
    (mayFix false m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 52).take 3 = ["אבל", "בעפר", "שחור"]) ∧
    (mayFix true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.LimeAndPotterClay
