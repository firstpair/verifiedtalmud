import VerifiedTalmud.Catalog
/-! 3:3:10. The first flag marks hot water in a first vessel, the second a flask placed in the draw-pot. Without the draw-pot the question is whether the hot water cooks. Put inside the draw-pot it becomes a secondary vessel, which does not cook. Rebbi Isaac the Elder (רבי יצחק רובא) has no catalog entry; Rebbi is written “רבי.” with a stop and is not checked. -/
namespace Talmud.FlaskInTheDrawPot
open Catalog

def words : List String := ["רִבִּי", "יִצְחָק", "רוֹבָא", "עָאַל", "מִיסְחֵי", "עִם", "רִבִּי.", "אֲמַר", "לֵיהּ.", "מָהוּ", "מִיתֵּן", "צְלוֹחִיתָא", "גַּוְא", "עֲגַלְתָא.", "אֲמַר", "לֵיהּ.", "הָכָא", "גַו", "נַטְלָא", "הִיא", "נַעֲשֵׂית", "כִּכְלִי", "שֵׁינִי."]

abbrev cooks (firstVessel inDrawPot : Bool) : Bool := firstVessel && !inDrawPot

theorem textualCase (f : Bool) :
    ((words.drop 9).take 4 = ["מָהוּ", "מִיתֵּן", "צְלוֹחִיתָא", "גַּוְא"]) ∧
    (cooks f false = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    ((words.drop 16).take 6 = ["הָכָא", "גַו", "נַטְלָא", "הִיא", "נַעֲשֵׂית", "כִּכְלִי"]) ∧
    (cooks true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FlaskInTheDrawPot
