import VerifiedTalmud.Catalog
/-! 2:4:4. The four numbers count the listed relatives by kind. “These” are the strong prohibitions of the Torah, which implies weaker ones below them; the list that follows is not empty. With the same numbering: two grandmothers, two grandfathers’ wives, two grandsons’ wives, and the wives of the mother’s brother and of the father’s maternal brother, eight in all. -/
namespace Talmud.EightSecondaryRelations
open Catalog

def words : List String := ["מְנַיִין", "לִשְׁנִיּוֹת.", "רִבִּי", "חוּנָה", "אָמַר.", "הָאֵל.", "קָשׁוֹת.", "מִיכָּן", "שֶׁיֵּשׁ", "לְמַטָּה", "מֵהֶן.", "וְאֵילּוּ", "הֵן", "הַשְּׁנִיּוֹת.", "אֵם", "אָבִיו.", "אֵם", "אִמּוֹ.", "אֵשֶׁת", "אֲבִי", "אָבִיו.", "וְאֵשֶׁת", "אֲבִי", "אִמּוֹ.", "אֵשֶׁת", "בֶּן", "בְּנוֹ.", "וְאֵשֶׁת", "בֶּן", "בִּתּוֹ.", "אֵשֶׁת", "אֲחִי", "אִמּוֹ.", "וְאֵשֶׁת", "אֲחִי", "אָבִיו", "מֵאִמּוֹ."]

abbrev secondaries (grandmothers grandfathersWives grandsonsWives unclesWives : Nat) : Nat := grandmothers + grandfathersWives + grandsonsWives + unclesWives

def inPassage (p : Person) : Bool :=
  if p = «rebbi-huna» then decide ((words.drop 2).take 3 = ["רִבִּי", "חוּנָה", "אָמַר."]) else
  false

theorem textualCase  :
    (inPassage «rebbi-huna» = true ∧
     (words.drop 7).take 4 = ["מִיכָּן", "שֶׁיֵּשׁ", "לְמַטָּה", "מֵהֶן."]) ∧
    (secondaries 2 2 2 2 > 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-huna» = true ∧
     (words.drop 30).take 7 = ["אֵשֶׁת", "אֲחִי", "אִמּוֹ.", "וְאֵשֶׁת", "אֲחִי", "אָבִיו", "מֵאִמּוֹ."]) ∧
    (secondaries 2 2 2 2 = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EightSecondaryRelations
