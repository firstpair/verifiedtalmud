import VerifiedTalmud.Catalog
/-! 6:1:13. The earlier mishnah and the comparison with strong drink both name a reviit. Express the reviit and olive volume in common units without assuming a conversion or ordering. The amount must meet exactly one threshold. -/
namespace Talmud.TwoMeasuresForNaziriteWine
open Catalog

def words : List String := ["מִשְׁנָה", "רִאשׁוֹנָה", "עַד", "שֶׁיִּשְׁתֶּה", "רְבִיעִית", "יַיִן.", "דַּהֲווֹן", "דָּרְשִׁין", "שֵׁכָר.", "מַה", "שֵׁכָר", "שֶׁנֶּאֱמַר", "לְהַלָּן", "רְבִיעִית", "אַף", "כָּאן", "רְבִיעִית.", "חָזְרוּ", "לוֹמַר.", "לֹא", "יֹאכַל.", "לֹא", "יִשְׁתֶּה.", "מָה", "אֲכִילָה", "כְזַיִת", "אַף", "שְׁתִיָיה", "כְּזַיִת."]

abbrev meets401 (amount minimum : Nat) := minimum ≤ amount

theorem textualCase  :
    ((words.drop 9).take 8 = ["מַה", "שֵׁכָר", "שֶׁנֶּאֱמַר", "לְהַלָּן", "רְבִיעִית", "אַף", "כָּאן", "רְבִיעִית."]) ∧
    (words[4]? = some "רְבִיעִית" ∧ words[4]? = words[13]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a r o : Nat) :
    ((words.drop 23).take 6 = ["מָה", "אֲכִילָה", "כְזַיִת", "אַף", "שְׁתִיָיה", "כְּזַיִת."]) ∧
    ((meets401 a r ↔ ¬ meets401 a o) ↔ (r ≤ a ∧ a < o) ∨ (o ≤ a ∧ a < r)) := by
  refine ⟨by decide, ?_⟩
  unfold meets401
  omega

end Talmud.TwoMeasuresForNaziriteWine
