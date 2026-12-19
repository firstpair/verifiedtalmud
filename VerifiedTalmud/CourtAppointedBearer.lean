import VerifiedTalmud.Catalog
/-! 1:3:3. Model the route given for a bearer from overseas who did not witness writing or signing. Hold return to the place of origin fixed and distinguish verification of signatures from appointment by the court. In the described sequence the bearer declares a court appointment after verification. An assertion of agency alone cannot supply a missing authentication. -/
namespace Talmud.CourtAppointedBearer
open Catalog

def words : List String := ["דּתַנֵּי.", "הַמֵּבִיא", "גֵט", "מִמְּדִינַת", "הַיָּם", "וְלֹא", "נִכְתַּב", "לְפָנָיו", "וְלֹא", "נֶחְתַּם", "לְפָנָיו.", "הֲרֵי", "מַחֲזִירוֹ", "לִמְקוֹמוֹ.", "וְעוֹשֶׂה", "עָלָיו", "בֵּית", "דִּין", "וּמְקַיְימוֹ", "בְחוֹתְמָיו", "וְאֵינוֹ", "צָרִיךְ", "שֶׁיֹּאמַר.", "בְּפָנַיי", "נִכְתַּב", "וּבְפָנַיי", "נֶחְתַּם.", "אֶלָּא", "אוֹמֵר.", "שָׁלִיחַ", "בֵּית", "דִּין", "אָנִי."]

def substituteRoute (returned signatures delegated : Bool) := returned && signatures && delegated

theorem textualCase (verified deputized : Bool) :
    ((words.drop 11).take 3 = ["הֲרֵי", "מַחֲזִירוֹ", "לִמְקוֹמוֹ."] ∧
     (words.drop 18).take 2 = ["וּמְקַיְימוֹ", "בְחוֹתְמָיו"]) ∧
    (substituteRoute true verified deputized = true ↔ verified = true ∧ deputized = true) := by
  refine ⟨by decide, ?_⟩
  cases verified <;> cases deputized <;> decide

theorem consequence (back : Bool) :
    ((words.drop 27).take 6 = ["אֶלָּא", "אוֹמֵר.", "שָׁלִיחַ", "בֵּית", "דִּין", "אָנִי."]) ∧
    (substituteRoute back false true = false) := by
  refine ⟨by decide, ?_⟩
  cases back <;> decide

end Talmud.CourtAppointedBearer
