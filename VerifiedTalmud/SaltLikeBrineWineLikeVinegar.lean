import VerifiedTalmud.Catalog
/-! 1:4:13. Rabbi Yehuda lets one put hot oil from the press into anything except a dish with vinegar or brine; salt counts as brine. The first flag is brine or salt; the second vinegar or wine. Rabbi Yehuda here is the tanna of the Mishna. Wine counts as vinegar, so a dish with either is excluded; a dish with neither is not. -/
namespace Talmud.SaltLikeBrineWineLikeVinegar
open Catalog

def words : List String := ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוּדָה", "מֶלַח", "כַּצִּיר", "יַיִן", "כַּחוֹמֶץ."]

abbrev excluded (brineLike vinegarLike : Bool) := brineLike || vinegarLike

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["דְּרִבִּי", "יוּדָה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוּדָה", "מֶלַח", "כַּצִּיר"]) ∧
    (excluded true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 2 = ["כַּצִּיר", "יַיִן"]) ∧
    (excluded b true = true ∧ excluded false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SaltLikeBrineWineLikeVinegar
