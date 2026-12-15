import VerifiedTalmud.Catalog
/-! 25b:7. The first flag marks a claim of lineage, the second that a close relative vouches for it. One of the two Sages, Rabbi Yehuda HaNasi or Rabbi Ḥiyya, elevated a son to the priesthood on his father’s word; which one is not stated. The other of the two elevated a man to Levite status on his brother’s word: given the claim, the relative’s testimony decides. -/
namespace Talmud.SonAndBrotherElevated
open Catalog

def words : List String := ["רבי", "ור'", "חייא", "חד", "העלה", "בן", "ע\"פ", "אביו", "לכהונה", "וחד", "העלה", "אח", "ע\"פ", "אחיו", "ללויה"]

abbrev elevated (lineageClaimed relativeVouches : Bool) : Bool := lineageClaimed && relativeVouches

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 1 = ["רבי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 2).take 1 = ["חייא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 7).take 2 = ["אביו", "לכהונה"]) ∧
    (elevated c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 13).take 2 = ["אחיו", "ללויה"]) ∧
    (elevated true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.SonAndBrotherElevated
