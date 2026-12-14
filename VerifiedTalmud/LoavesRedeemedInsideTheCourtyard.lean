import VerifiedTalmud.Catalog
/-! 48a:4–6. The first flag says the redemption takes place inside the courtyard, the second that the loaves become non-sacred by themselves. Rav Ḥisda holds the baraita follows Rabbi, with redemption inside; since the loaves become non-sacred on their own, no one brings non-sacred food into the courtyard. The first flag selects Rabbi’s view that slaughter consecrates the loaves, the second says they were taken out. On Rabbi’s view loaves taken out are disqualified by leaving, so redemption outside must follow Rabbi Elazar son of Rabbi Shimon. Ravina, who raised the objection, is left unnamed because the catalog has more than one Ravina. -/
namespace Talmud.LoavesRedeemedInsideTheCourtyard
open Catalog

def paragraph4 : List String := ["אמר", "להו", "רב", "חסדא", "לעולם", "כרבי", "ופריק", "להו", "גוואי", "וחולין", "ממילא", "קא", "הוויין"]
def paragraph5 : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "והתניא", "כשהוא", "פודן", "אין", "פודן", "אלא", "בחוץ"]
def paragraph6 : List String := ["הא", "ודאי", "רבי", "אלעזר", "בר'", "שמעון", "היא", "דאי", "רבי", "הא", "איפסלו", "להו", "ביוצא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev bringsInChullin (insideCourtyard becomesChullinByItself : Bool) := insideCourtyard && !becomesChullinByItself
abbrev disqualifiedOutside (rabbiView takenOut : Bool) := rabbiView && takenOut

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 5 = ["אמר", "להו", "רב", "חסדא", "לעולם"]) else
  if p = «rabi» then decide ((words.drop 4).take 3 = ["לעולם", "כרבי", "ופריק"]) else
  if p = «rav-ashi» then decide ((words.drop 16).take 3 = ["לרב", "אשי", "והתניא"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 25).take 6 = ["הא", "ודאי", "רבי", "אלעזר", "בר'", "שמעון"]) else
  false

theorem textualCase (i b : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 6).take 7 = ["ופריק", "להו", "גוואי", "וחולין", "ממילא", "קא", "הוויין"]) ∧
    (bringsInChullin i b = false ↔ i = false ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases b <;> decide

theorem consequence (r o : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 32).take 6 = ["דאי", "רבי", "הא", "איפסלו", "להו", "ביוצא"]) ∧
    (disqualifiedOutside r o = false ↔ r = false ∨ o = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases o <;> decide

end Talmud.LoavesRedeemedInsideTheCourtyard
