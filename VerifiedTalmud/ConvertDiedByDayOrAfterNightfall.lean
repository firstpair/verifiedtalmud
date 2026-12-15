import VerifiedTalmud.Catalog
/-! 71a:1–3. If the convert died while it was day the acquirer prohibits carrying whether or not another took possession; if he died after nightfall, carrying stays permitted for that Shabbat. The flags mark death by day and taking possession. Rav Pappa says to read “even though he did not take possession”, and the Gemara objects that the baraita says “even though he took possession”; anyone the model marks as proposing the correction is Rav Pappa. -/
namespace Talmud.ConvertDiedByDayOrAfterNightfall
open Catalog

def paragraph1 : List String := ["אע\"פ", "שהחזיק", "ישראל", "אחר", "בנכסיו", "אוסר", "משחשיכה", "אע\"פ", "שלא", "החזיק", "ישראל", "אחר", "אינו", "אוסר"]
def paragraph2 : List String := ["הא", "גופא", "קשיא", "אמרת", "מבעוד", "יום", "אע\"פ", "שהחזיק", "ולא", "מיבעיא", "כי", "לא", "החזיק", "אדרבה", "כי", "לא", "החזיק", "לא", "אסר"]
def paragraph3 : List String := ["אמר", "רב", "פפא", "אימא", "אע\"פ", "שלא", "החזיק", "והא", "אע\"פ", "שהחזיק", "קתני"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev prohibits (diedByDay tookPossession : Bool) : Bool := diedByDay && (tookPossession || !tookPossession)
abbrev corrects (p : Person) : Bool := decide (p = «rav-pappa»)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 33).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 4).take 3 = ["בנכסיו", "אוסר", "משחשיכה"]) ∧
    (prohibits true t = true ∧ prohibits false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 33).take 4 = ["אמר", "רב", "פפא", "אימא"]) ∧
    (∀ p : Person, corrects p = true → p = «rav-pappa») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.ConvertDiedByDayOrAfterNightfall
