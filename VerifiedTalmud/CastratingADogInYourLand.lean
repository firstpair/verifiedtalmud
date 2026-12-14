import VerifiedTalmud.Catalog
/-! 14b:10. The first flag says the animal is fit for the altar, the second follows ben Zoma’s reading. “Nor shall you do so in your land” extends the prohibition to everything in your land, so it covers animals unfit for the altar. The first flag says one is concerned for Shmuel’s statement, the second that the woman is a pregnant virgin. The question is whether such concern bars her from the High Priest. -/
namespace Talmud.CastratingADogInYourLand
open Catalog

def words : List String := ["שאלו", "את", "בן", "זומא", "מהו", "לסרוסי", "כלבא", "אמר", "להם", "(ויקרא", "כב,", "כד)", "ובארצכם", "לא", "תעשו", "כל", "שבארצכם", "לא", "תעשו", "שאלו", "את", "בן", "זומא", "בתולה", "שעיברה", "מהו", "לכ\"ג", "מי", "חיישינן", "לדשמואל", "דאמר", "שמואל"]

abbrev castrationForbidden (fitForAltar benZomaReading : Bool) := fitForAltar || benZomaReading
abbrev mayMarry (concernForShmuel pregnantVirgin : Bool) := !pregnantVirgin || !concernForShmuel

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-zoma» then decide ((words.drop 0).take 5 = ["שאלו", "את", "בן", "זומא", "מהו"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 30).take 2 = ["דאמר", "שמואל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «shimon-b-zoma» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 7 = ["ובארצכם", "לא", "תעשו", "כל", "שבארצכם", "לא", "תעשו"]) ∧
    (castrationForbidden false true = true ∧ castrationForbidden f false = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-b-zoma» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 4 = ["בתולה", "שעיברה", "מהו", "לכ\"ג"]) ∧
    (mayMarry s true = !s ∧ mayMarry s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CastratingADogInYourLand
