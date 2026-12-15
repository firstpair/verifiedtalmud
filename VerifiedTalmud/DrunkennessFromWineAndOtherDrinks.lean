import VerifiedTalmud.Catalog
/-! 45b:9–10. A priest drunk on wine desecrates the service, and the mishna lists only blemishes that do not. The first flag is that the intoxication is from wine; the second that the ruling follows Rabbi Yehuda. Drunkenness from other intoxicants, not as Rabbi Yehuda, who holds that one who ate pressed figs of Keila or drank milk or honey and entered the Temple is liable. Rabbi Yehuda is taken to be the Tanna Rabbi Yehuda bar Ilai. -/
namespace Talmud.DrunkennessFromWineAndOtherDrinks
open Catalog

def paragraph9 : List String := ["החרש", "השוטה", "והשכור:", "שכור", "מחיל", "עבודה", "בהדי", "מומי", "דמחילי", "עבודה", "בעי", "למיחשב"]
def paragraph10 : List String := ["בשאר", "דברים", "המשכרים", "ודלא", "כר'", "יהודה", "דתניא", "אכל", "דבילה", "קעילית", "ושתה", "חלב", "או", "דבש", "נכנס", "למקדש", "חייב:"]

def words : List String := paragraph9 ++ paragraph10
abbrev desecratesService (fromWine rabbiYehuda : Bool) := fromWine || rabbiYehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 2 = ["כר'", "יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 3 = ["שכור", "מחיל", "עבודה"]) ∧
    (desecratesService true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 9 = ["אכל", "דבילה", "קעילית", "ושתה", "חלב", "או", "דבש", "נכנס", "למקדש"]) ∧
    (desecratesService false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DrunkennessFromWineAndOtherDrinks
