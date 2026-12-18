import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 41a:2–3. The first flag says the flour went into ḥaroset (otherwise mustard), the second follows the Rabbis rather than Rabbi Meir. Into ḥaroset, all agree it is burned at once. Rav Kahana is not named, following the project’s rule for plain Rav Kahana. He does not accept the distinction: for the Rabbis even ḥaroset may be eaten. -/
namespace Talmud.FlourInHarosetOrMustard
open Catalog

def paragraph2 : List String := ["לדרב", "כהנא", "דאמר", "רב", "כהנא", "מחלוקת", "לתוך", "החרדל", "אבל", "לתוך", "החרוסת", "דברי", "הכל", "ישרף", "מיד"]
def paragraph3 : List String := ["א\"ל", "לא", "שמיע", "לי", "כלומר", "לא", "סבירא", "לי"]

def words : List String := paragraph2 ++ paragraph3
abbrev burnNowKahana (inHaroset rabbis : Bool) : Bool := inHaroset || !rabbis
abbrev burnNowHuna (inHaroset rabbis : Bool) : Bool := !rabbis


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((paragraph2.drop 2).take 3 = ["דאמר", "רב", "כהנא"]) else
  false

theorem textualCase (r : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    (((words.drop 8).take 7 = ["אבל", "לתוך", "החרוסת", "דברי", "הכל", "ישרף", "מיד"]) ∧
    (burnNowKahana true r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    (((words.drop 16).take 7 = ["לא", "שמיע", "לי", "כלומר", "לא", "סבירא", "לי"]) ∧
    (burnNowHuna a true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FlourInHarosetOrMustard
