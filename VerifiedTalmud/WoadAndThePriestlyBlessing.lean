import VerifiedTalmud.Catalog
/-! 4:8:1. Compare the listed hand blemishes alone with the expanded list including woad staining. Keep visible woad staining fixed. No claim is made about other sources of distraction. -/
namespace Talmud.WoadAndThePriestlyBlessing
open Catalog

def words : List String := ["משנה:", "כֹּהֵן", "שֶׁיֵּשׁ", "בְּיָדָיו", "מוּמִין", "לֹא", "יִשָּא", "אֶת", "כַּפָּיו.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "אַף", "מִי", "שֶׁהָיוּ", "יָדָיו", "צְבוּעוֹת", "אִסַטִיס", "לֹא", "יִשָּׂא", "אֶת", "כַּפָּיו", "מִפְּנֵי", "שֶׁהָעָם", "מִסְתַּכְּלִין", "בּוֹ:"]

abbrev barred (yehuda blemish dyed : Bool) := blemish || (yehuda && dyed)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (b d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 8 = ["כֹּהֵן", "שֶׁיֵּשׁ", "בְּיָדָיו", "מוּמִין", "לֹא", "יִשָּא", "אֶת", "כַּפָּיו."] ∧
     (words.drop 9).take 9 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "אַף", "מִי", "שֶׁהָיוּ", "יָדָיו", "צְבוּעוֹת", "אִסַטִיס"]) ∧
    (barred true b d ≠ barred false b d ↔ b = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 8 = ["לֹא", "יִשָּׂא", "אֶת", "כַּפָּיו", "מִפְּנֵי", "שֶׁהָעָם", "מִסְתַּכְּלִין", "בּוֹ:"]) ∧
    (barred true b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WoadAndThePriestlyBlessing
