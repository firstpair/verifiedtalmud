import VerifiedTalmud.Catalog
/-! 7:12:1. Limit this comparison to the two sides explicitly named. The exact threshold itself is not an additional zone in the model. Classify both specified features with the inside even though neither is described as ordinary interior space. -/
namespace Talmud.WindowsAndTheThicknessOfTheWall
open Catalog

def words : List String := ["משנה:", "אֵבֶר", "שֶׁיָּצָא", "מִקְצָתוֹ", "חוֹתֵךְ", "עַד", "שֶׁמַּגִּיעַ", "לָעֶצֶם", "וְקוֹלֵף", "עַד", "שֶׁמַּגִּיעַ", "לַפֶּרֶק", "וְחוֹתֵךְ", "וּבַמּוּקְדָּשִׁין", "קוֹצֵץ", "בַּקּוֹפִיץ", "שֶׁאֵין", "בּוֹ", "מִשּׁוּם", "שְׁבִירַת", "הָעֶצֶם.", "מִן", "הָאֲגֹף", "וְלִפְנִים", "כְּלִפְנִים", "מִן", "הָאֲגֹף", "וְלַחוּץ", "כְּלַחוּץ.", "הַחַלּוֹנוֹת", "וְעוֹבִי", "הַחוֹמָה", "כְּלִפְנִים:"]

inductive Zone1160 where
  | inner | outer | window | wall
  deriving DecidableEq
open Zone1160
def inside1160 : Zone1160 → Bool
  | outer => false
  | _ => true

theorem textualCase (z : Zone1160) :
    ((words.drop 21).take 8 = ["מִן", "הָאֲגֹף", "וְלִפְנִים", "כְּלִפְנִים", "מִן", "הָאֲגֹף", "וְלַחוּץ", "כְּלַחוּץ."]) ∧
    (z ∈ [inner,outer] → (inside1160 z = true ↔ z = inner)) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

theorem consequence (z : Zone1160) :
    ((words.drop 29).take 4 = ["הַחַלּוֹנוֹת", "וְעוֹבִי", "הַחוֹמָה", "כְּלִפְנִים:"]) ∧
    (z ∈ [window,wall] → inside1160 z = inside1160 inner) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

end Talmud.WindowsAndTheThicknessOfTheWall
