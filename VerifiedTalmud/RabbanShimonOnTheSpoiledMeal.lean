import VerifiedTalmud.Catalog
/-! 93b:12–13. One who gave a meal to another to prepare and he spoiled it pays for his shame and the shame of his guests. Rabban Shimon ben Gamliel of this baraita is taken to be the Tanna of Yavne, rabban-shimon-b-gamliel-(ii). The first flag is that the meal was spoiled; the second that guests were invited. While the cloth was spread over the doorway guests entered; once it was removed they did not. The first flag is that the cloth is spread; the second that the person is a guest. -/
namespace Talmud.RabbanShimonOnTheSpoiledMeal
open Catalog

def paragraph12 : List String := ["רשב\"ג", "אומר", "נותן", "לו", "דמי", "בושתו", "ודמי", "בושת", "אורחיו", "וכן", "היה", "רבן", "שמעון", "בן", "גמליאל", "אומר", "מנהג", "גדול", "היה", "בירושלים", "המוסר", "סעודה", "לחברו", "וקלקלה", "נותן", "לו", "דמי", "בשתו", "ודמי", "בושת", "אורחיו"]
def paragraph13 : List String := ["עוד", "מנהג", "גדול", "היה", "בירושלים", "מפה", "פרוסה", "על", "גבי", "הפתח", "כל", "זמן", "שמפה", "פרוסה", "אורחין", "נכנסין", "נסתלקה", "המפה", "אין", "האורחין", "נכנסין:"]

def words : List String := paragraph12 ++ paragraph13
abbrev payShame (spoiledMeal guestsInvited : Bool) : Bool := spoiledMeal && guestsInvited
abbrev guestsEnter (clothSpread : Bool) (invited : Bool) : Bool := clothSpread && invited

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 11).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 20).take 11 = ["המוסר", "סעודה", "לחברו", "וקלקלה", "נותן", "לו", "דמי", "בשתו", "ודמי", "בושת", "אורחיו"]) ∧
    (payShame true true = true ∧ payShame s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 41).take 10 = ["כל", "זמן", "שמפה", "פרוסה", "אורחין", "נכנסין", "נסתלקה", "המפה", "אין", "האורחין"]) ∧
    (guestsEnter true true = true ∧ guestsEnter false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.RabbanShimonOnTheSpoiledMeal
