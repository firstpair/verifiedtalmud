import VerifiedTalmud.Catalog
/-! 122b:11. The flags mark Torah scholars and their being taught of the Lord. Torah scholars increase peace, as “all your children shall be taught of the Lord”. Rabbi Elazar is taken to be Rabbi Elazar ben Pedat and Rabbi Ḥanina to be Rabbi Ḥanina bar Ḥama. The flags mark all the children taught of the Lord and some left untaught. “Great shall be the peace of your children” when all are taught. -/
namespace Talmud.TaughtOfTheLordIncreasePeace
open Catalog

def words : List String := ["אמר", "רבי", "אלעזר", "אמר", "רבי", "חנינא", "תלמידי", "חכמים", "מרבים", "שלום", "בעולם", "שנאמר", "(ישעיהו", "נד,", "יג)", "וכל", "בניך", "למודי", "ה'", "ורב", "שלום", "בניך:"]

abbrev increasePeace (scholars taughtOfTheLord : Bool) := scholars && taughtOfTheLord
abbrev greatPeace (allTaught someUntaught : Bool) := allTaught && !someUntaught

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "אלעזר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 3).take 3 = ["אמר", "רבי", "חנינא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 6).take 5 = ["תלמידי", "חכמים", "מרבים", "שלום", "בעולם"]) ∧
    (increasePeace true true = true ∧ increasePeace false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 15).take 3 = ["וכל", "בניך", "למודי"]) ∧
    (greatPeace true false = true ∧ greatPeace a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TaughtOfTheLordIncreasePeace
