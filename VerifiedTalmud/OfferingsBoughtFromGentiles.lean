import VerifiedTalmud.Catalog
/-! 24a:14. Rabbi Eliezer would disqualify all offerings bought from gentiles, for fear of bestiality. The first flag says the animal was bought from a gentile, the second that this baraita is followed. ר"א is left unnamed, since it can stand for Eliezer or Elazar. One of the two, Rabbi Ami or Rabbi Yitzḥak Nappaḥa, unspecified. The rule depends on the purchase: an animal not bought from a gentile is never disqualified on this ground. -/
namespace Talmud.OfferingsBoughtFromGentiles
open Catalog

def words : List String := ["יתיב", "ר'", "אמי", "ורבי", "יצחק", "נפחא", "אקלעא", "דר'", "יצחק", "נפחא", "פתח", "חד", "מינייהו", "ואמר", "וכן", "היה", "ר\"א", "פוסל", "בכל", "הקרבנות", "כולן"]

abbrev disqualified (boughtFromGentile followsBaraita : Bool) : Bool := boughtFromGentile && followsBaraita

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 0).take 3 = ["יתיב", "ר'", "אמי"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 3).take 4 = ["ורבי", "יצחק", "נפחא", "אקלעא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 14).take 7 = ["וכן", "היה", "ר\"א", "פוסל", "בכל", "הקרבנות", "כולן"]) ∧
    (disqualified true true = true ∧ disqualified false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 10).take 4 = ["פתח", "חד", "מינייהו", "ואמר"]) ∧
    (disqualified b false = false ∧ disqualified false true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OfferingsBoughtFromGentiles
