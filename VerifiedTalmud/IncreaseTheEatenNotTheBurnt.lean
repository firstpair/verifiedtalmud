import VerifiedTalmud.Catalog
/-! 4:4:10–11. The first flag marks heave that is eaten, the second that both rulings are rabbinic. It is better to increase what is eaten than what is burnt. The first flag marks impurity coming from the person’s own body, the second impurity that came from outside. The Sage is left unnamed: the paragraph does not settle which Rebbi Yose is meant. -/
namespace Talmud.IncreaseTheEatenNotTheBurnt
open Catalog

def paragraph10 : List String := ["וְזוֹ", "וְזוֹ", "מִדִּבְרֵיהֶן", "הוּא.", "מוּטָּב", "לְרַבּוֹת", "בְּנֶאֱכֶלֶת", "וְלֹא", "לְרַבּוֹת", "בְּנִשְׂרֶפֶת."]
def paragraph11 : List String := ["אוּף", "רִבִּי", "יוֹסֵה", "מוֹדֶה", "בָהּ", "חוֹמֶר", "הוּא", "בְּדָבָר", "שֶׁהַטּוּמְאָה", "יוֹצְאָה", "מִגּוּפוֹ."]

def words : List String := paragraph10 ++ paragraph11
abbrev preferIncrease (eaten rabbinic : Bool) : Bool := rabbinic && eaten
abbrev moreSevere (fromBody fromOutside : Bool) : Bool := fromBody && !fromOutside

theorem textualCase (e : Bool) :
    ((words.drop 4).take 5 = ["מוּטָּב", "לְרַבּוֹת", "בְּנֶאֱכֶלֶת", "וְלֹא", "לְרַבּוֹת"]) ∧
    (preferIncrease e true = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (o : Bool) :
    ((words.drop 15).take 5 = ["חוֹמֶר", "הוּא", "בְּדָבָר", "שֶׁהַטּוּמְאָה", "יוֹצְאָה"]) ∧
    (moreSevere true o = !o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.IncreaseTheEatenNotTheBurnt
