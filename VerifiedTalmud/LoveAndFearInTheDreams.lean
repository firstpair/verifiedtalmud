import VerifiedTalmud.Catalog
/-! 31a:12. The first flag marks service from love, the second from fear; either suffices for Rava’s verdict that both are completely righteous. The student read the verse about “those who love Your name” (first flag), not the verse about those who fear (second flag); he serves from love. -/
namespace Talmud.LoveAndFearInTheDreams
open Catalog

def words : List String := ["הנהו", "תרי", "תלמידי", "דהוו", "יתבי", "קמיה", "דרבא", "חד", "אמר", "ליה", "אקריון", "בחלמאי", "(תהלים", "לא,", "כ)", "מה", "רב", "טובך", "אשר", "צפנת", "ליראיך", "וחד", "אמר", "ליה", "אקריון", "בחלמאי", "(תהלים", "ה,", "יב)", "וישמחו", "כל", "חוסי", "בך", "לעולם", "ירננו", "ויעלצו", "בך", "אוהבי", "שמך", "אמר", "להו", "תרוייכו", "רבנן", "צדיקי", "גמורי", "אתון", "מר", "מאהבה", "ומר", "מיראה"]

abbrev completelyRighteous (fromLove fromFear : Bool) := fromLove || fromFear
abbrev servesFromLove (versOfLovers verseOfFearers : Bool) := versOfLovers && !verseOfFearers

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 2 = ["קמיה", "דרבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 46).take 4 = ["מר", "מאהבה", "ומר", "מיראה"]) ∧
    (completelyRighteous l true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 37).take 2 = ["אוהבי", "שמך"]) ∧
    (servesFromLove true f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LoveAndFearInTheDreams
