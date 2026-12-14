import VerifiedTalmud.Catalog
/-! 15b:16. The first flag marks the angels’ wish to push him, the second his worthiness to use the divine glory, which the Holy One affirms. The first flag marks ascending in peace, the second descending in peace; both hold of him. He is written ר"ע in this clause and spelled out in the next. -/
namespace Talmud.LeaveThisElderWorthyOfGlory
open Catalog

def words : List String := ["ר\"ע", "עלה", "בשלום", "וירד", "בשלום", "ועליו", "הכתוב", "אומר", "(שיר", "השירים", "א,", "ד)", "משכני", "אחריך", "נרוצה", "ואף", "רבי", "עקיבא", "בקשו", "מלאכי", "השרת", "לדוחפו", "אמר", "להם", "הקב\"ה", "הניחו", "לזקן", "זה", "שראוי", "להשתמש", "בכבודי"]

abbrev pushedAway (angelsWish worthyOfGlory : Bool) := angelsWish && !worthyOfGlory
abbrev unharmed (ascendedInPeace descendedInPeace : Bool) := ascendedInPeace && descendedInPeace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 15).take 3 = ["ואף", "רבי", "עקיבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 25).take 6 = ["הניחו", "לזקן", "זה", "שראוי", "להשתמש", "בכבודי"]) ∧
    (pushedAway true true = false ∧ pushedAway true false = true ∧ pushedAway false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (d a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 4 = ["עלה", "בשלום", "וירד", "בשלום"]) ∧
    (unharmed true true = true ∧ unharmed false d = false ∧ unharmed a false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

end Talmud.LeaveThisElderWorthyOfGlory
