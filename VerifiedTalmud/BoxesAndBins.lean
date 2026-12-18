import VerifiedTalmud.Catalog
/-! 4:8:3. The flags say whether they are boxes and whether in one attic. Bins are not moved. -/
namespace Talmud.BoxesAndBins
open Catalog

def words : List String := ["שְׁתֵּי", "קוֹפּוֹת", "בִּשְׁתֵּי", "עֲלִיּוֹת", "וּשְׁתֵי", "מְגוֹרוֹת", "בַּעֲלִיָּיה", "אַחַת.", "אֲבָל", "שְׁתֵּי", "מְגוֹרוֹת", "בִּשְׁתֵּי", "עֲלִיּוֹת", "לֹא", "בְדָא.", "מַה", "בֵּין", "קוּפּוֹת", "לִמְגוֹרוֹת.", "קוּפּוֹת", "דַּרְכָּן", "לְהִתְפַּנּוֹת.", "מְגוֹרוֹת", "אֵין", "דַּרְכָּן", "לְהִתְפַּנּוֹת."]

abbrev combined2715 (boxes sameAttic : Bool) : Bool := boxes || sameAttic

theorem textualCase  :
    ((words.drop 0).take 8 = ["שְׁתֵּי", "קוֹפּוֹת", "בִּשְׁתֵּי", "עֲלִיּוֹת", "וּשְׁתֵי", "מְגוֹרוֹת", "בַּעֲלִיָּיה", "אַחַת."]) ∧
    (combined2715 true false = true ∧ combined2715 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 7 = ["קוּפּוֹת", "דַּרְכָּן", "לְהִתְפַּנּוֹת.", "מְגוֹרוֹת", "אֵין", "דַּרְכָּן", "לְהִתְפַּנּוֹת."]) ∧
    (combined2715 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BoxesAndBins
