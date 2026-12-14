import VerifiedTalmud.Catalog
/-! 110a:7. Ravina asks Rav Ashi. The first flag marks a betrothal by money, which the Sages annul by declaring the money ownerless; the second marks the Sages declaring the intercourse promiscuous, which annuls a betrothal by intercourse. Rav Yehuda reports the ruling in Shmuel’s name and Rabbi Elazar states the same, one ruling each. -/
namespace Talmud.BetrothalByIntercourseAnnulled
open Catalog

def words : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "תינח", "דקדיש", "בכספא", "קדיש", "בביאה", "מאי", "שויוה", "רבנן", "לבעילתו", "בעילת", "זנות", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "אליעזר", "וכן", "אמר", "רבי", "אלעזר", "הלכה", "כרבי", "אליעזר:"]

abbrev annulled (byMoney declaredPromiscuous : Bool) := byMoney || declaredPromiscuous
abbrev rulings (shmuelVia elazar : Nat) : Nat := shmuelVia + elazar

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 2).take 3 = ["רבינא", "לרב", "אשי"]) else
  if p = «rav-ashi» then decide ((words.drop 3).take 3 = ["לרב", "אשי", "תינח"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 17).take 4 = ["רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 19).take 3 = ["אמר", "שמואל", "הלכה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 22).take 3 = ["כרבי", "אליעזר", "וכן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 24).take 4 = ["וכן", "אמר", "רבי", "אלעזר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 11).take 5 = ["שויוה", "רבנן", "לבעילתו", "בעילת", "זנות"]) ∧
    (annulled true d = true ∧ annulled false true = true ∧ annulled false false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Nat) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 21).take 10 = ["הלכה", "כרבי", "אליעזר", "וכן", "אמר", "רבי", "אלעזר", "הלכה", "כרבי", "אליעזר:"]) ∧
    (a = 1 → b = 1 → rulings a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold rulings
  omega

end Talmud.BetrothalByIntercourseAnnulled
