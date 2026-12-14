import VerifiedTalmud.Catalog
/-! 101b:13–14. The first flag marks that he deceived her by a betrothal and a divorce, the second that she evicted him in turn. Rav Huna, son of Rav Yehoshua, applies the verse: as he did, so shall be done to him. The first flag marks a courtyard that stands to be rented, the second that the tenant deceived her; she may say that he is like a preying lion to her. -/
namespace Talmud.WineBoatOnTheRoad
open Catalog

def paragraph13 : List String := ["ההוא", "גברא", "דזבן", "ארבא", "דחמרא", "לא", "אשכח", "דוכתא", "לאותוביה", "אמר", "לה", "לההיא", "איתתא", "אית", "לך", "דוכתא", "לאוגרי", "אמרה", "ליה", "לא", "אזל", "קדשה", "יהבה", "ליה", "דוכתא", "לעייליה", "אזל", "לביתיה", "כתב", "לה", "גיטא", "שדר", "לה", "אזלא", "איהי", "אגרא", "שקולאי", "מיניה", "וביה", "אפיקתיה", "ואותביה", "בשבילא", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "כאשר", "עשה", "כן", "יעשה", "לו", "גמולו", "ישוב", "בראשו"]
def paragraph14 : List String := ["לא", "מיבעיא", "חצר", "דלא", "קיימא", "לאגרא", "אלא", "אפילו", "חצר", "דקיימא", "לאגרא", "אמרה", "ליה", "לכ\"ע", "ניחא", "לי", "לאוגורי", "ולך", "לא", "ניחא", "לי", "דדמית", "עלי", "כי", "אריא", "ארבא:"]

def words : List String := paragraph13 ++ paragraph14
abbrev mayEvict (standsForRent deceivedHer : Bool) := !standsForRent || deceivedHer
abbrev repaidInKind (deceived evictedLikewise : Bool) := !deceived || evictedLikewise

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 43).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 48).take 5 = ["כאשר", "עשה", "כן", "יעשה", "לו"]) ∧
    (repaidInKind true true = true ∧ repaidInKind true false = false ∧ repaidInKind false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 63).take 4 = ["אפילו", "חצר", "דקיימא", "לאגרא"]) ∧
    (mayEvict true true = true ∧ mayEvict true false = false ∧ mayEvict false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WineBoatOnTheRoad
