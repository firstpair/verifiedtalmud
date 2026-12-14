import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 49a:15. The flags mark fat on the abomasum and Rabbi Yishmael’s view, which he reports from his forefathers. Rabbi Yitzḥak bar Naḥmani, citing Rabbi Oshaya, says the priests treated it as permitted. The flags mark a priestly Sage and a ruling that favours priests. Yishmael, a priest, supports the priests. Rabbi Yishmael is taken to be Rabbi Yishmael ben Elisha. -/
namespace Talmud.FatOnTheAbomasumForPriests
open Catalog

def words : List String := ["ניקבה", "הקבה:", "אמר", "רבי", "יצחק", "בר", "נחמני", "א\"ר", "אושעיא", "חלב", "שע\"ג", "קבה", "כהנים", "נהגו", "בו", "היתר", "כרבי", "ישמעאל", "שאמר", "משום", "אבותיו", "וסימניך", "ישמעאל", "כהנא", "מסייע", "כהני"]

abbrev priestsEat (onAbomasum yishmaelView : Bool) := onAbomasum && yishmaelView
abbrev mnemonicFits (priestlySage supportsPriests : Bool) := priestlySage && supportsPriests

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-nahmani» then decide ((words.drop 3).take 4 = ["רבי", "יצחק", "בר", "נחמני"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 7).take 2 = ["א\"ר", "אושעיא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 16).take 2 = ["כרבי", "ישמעאל"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yitzhak-b-nahmani» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 12).take 4 = ["כהנים", "נהגו", "בו", "היתר"]) ∧
    (priestsEat true true = true ∧ priestsEat t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yitzhak-b-nahmani» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 21).take 5 = ["וסימניך", "ישמעאל", "כהנא", "מסייע", "כהני"]) ∧
    (mnemonicFits true true = true ∧ mnemonicFits p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FatOnTheAbomasumForPriests
