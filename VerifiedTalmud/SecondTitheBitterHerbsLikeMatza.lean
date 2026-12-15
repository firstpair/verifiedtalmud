import VerifiedTalmud.Catalog
/-! 39b:9–11. The first flag says one follows Rabbi Akiva, who allows second-tithe matza, the second that rabbinic enactments follow the Torah model. For Rabbi Akiva there is no question, so Rami bar Ḥama asks only under Rabbi Yosei HaGelili. Rava reasons that matza and bitter herbs are alike: under Rabbi Yosei HaGelili, with enactments modelled on Torah law, second-tithe bitter herbs do not suffice. -/
namespace Talmud.SecondTitheBitterHerbsLikeMatza
open Catalog

def paragraph9 : List String := ["בעי", "רמי", "בר", "חמא", "מהו", "שיצא", "אדם", "ידי", "חובתו", "במרור", "של", "מעשר", "שני", "בירושלים", "אליבא", "דר'", "עקיבא", "לא", "תיבעי", "לך", "השתא", "במצה", "דאורייתא", "נפיק", "במרור", "דרבנן", "מיבעי'"]
def paragraph10 : List String := ["כי", "תיבעי", "לך", "אליבא", "דר'", "יוסי", "הגלילי", "מאי", "במצה", "דאורייתא", "הוא", "דלא", "נפיק", "אבל", "מרור", "דרבנן", "נפיק"]
def paragraph11 : List String := ["או", "דילמא", "כל", "דתקינו", "רבנן", "כעין", "דאורייתא", "תקון", "אמר", "רבא", "מסתברא", "מצה", "ומרור:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev fulfillsWithTitheMaror (akivaView rabbinicLikeTorah : Bool) : Bool := akivaView || !rabbinicLikeTorah

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 15).take 2 = ["דר'", "עקיבא"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 31).take 3 = ["דר'", "יוסי", "הגלילי"]) else
  if p = «rava» then decide ((words.drop 53).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 6 = ["אליבא", "דר'", "עקיבא", "לא", "תיבעי", "לך"]) ∧
    (fulfillsWithTitheMaror true true = true ∧ fulfillsWithTitheMaror true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rava» = true ∧
     (words.drop 52).take 5 = ["אמר", "רבא", "מסתברא", "מצה", "ומרור:"]) ∧
    (fulfillsWithTitheMaror a b = false ↔ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SecondTitheBitterHerbsLikeMatza
