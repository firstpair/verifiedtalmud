import VerifiedTalmud.Catalog
/-! 26b:8. For the sake of conversion, but not to remove a worm. The flags mark a Jewish circumciser and the purpose of conversion. Rabbi Meir: never, because gentiles are suspected of bloodshed. -/
namespace Talmud.CircumcisionForConversionNotForAWorm
open Catalog

def words : List String := ["ת\"ר", "ישראל", "מל", "את", "העובד", "כוכבים", "לשום", "גר", "לאפוקי", "לשום", "מורנא", "דלא", "ועובד", "כוכבים", "לא", "ימול", "ישראל", "מפני", "שחשודין", "על", "שפיכות", "דמים", "דברי", "רבי", "מאיר"]

abbrev mayCircumcise (jewCircumcises forConversion : Bool) : Bool := jewCircumcises && forConversion

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 22).take 3 = ["דברי", "רבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 7 = ["ישראל", "מל", "את", "העובד", "כוכבים", "לשום", "גר"]) ∧
    (mayCircumcise true true = true ∧ mayCircumcise true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 5 = ["ועובד", "כוכבים", "לא", "ימול", "ישראל"]) ∧
    (mayCircumcise false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CircumcisionForConversionNotForAWorm
