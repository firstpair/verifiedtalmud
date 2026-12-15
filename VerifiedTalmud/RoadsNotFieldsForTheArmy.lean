import VerifiedTalmud.Catalog
/-! 7:3:3. The number counts the conditions: road not field, settlement not wilderness, plain not mountains. The flags mark a road and a field. They go on the road and not through fields. The speaker is Rebbi Eliezer ben Jacob, whose two catalog entries cannot yet be told apart, so he is left unnamed. -/
namespace Talmud.RoadsNotFieldsForTheArmy
open Catalog

def words : List String := ["תַּנֵּי", "רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקֹב", "אוֹמֵר", "לֹא", "[בָא", "הַכָּתוּב]", "אֶלָּא", "לְהַשְׁווֹת", "לָהֶן", "אֶת", "הַדֶּרֶךְ", "וְלוֹמַר.", "בַּדֶּרֶךְ", "יֵלְכוּ", "וְלֹא", "בַשָּׂדוֹת.", "בְּיִישׁוּב", "יֵלְכוּ", "וְלֹא", "בַמִּדְבָּר.", "בָּעֲרָבָה", "יֵלְכוּ", "לֹא", "בֶהָרִים."]

abbrev prepared (conditions : Nat) (all : Bool) : Nat := if all then conditions else 0
abbrev onRoad (road field : Bool) : Bool := road && !field

theorem textualCase  :
    ((words.drop 15).take 3 = ["בַּדֶּרֶךְ", "יֵלְכוּ", "וְלֹא"]) ∧
    (prepared 3 true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 3 = ["בָּעֲרָבָה", "יֵלְכוּ", "לֹא"]) ∧
    (onRoad true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RoadsNotFieldsForTheArmy
