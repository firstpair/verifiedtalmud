import VerifiedTalmud.Catalog
/-! 3:4:1–2. The mishnah: on fast days the shofar was of bent rams’ horns, with two trumpets in the middle, and the trumpets were drawn out because the duty of the day is with them. The model returns the horn and the longer sound. Rebbi Jonah says: so that they bend their hearts in prayer. He is left unnamed because his name ends in a full stop (יונה.), which the word check cannot match. The model ties the bent horn to the fast day. -/
namespace Talmud.BentHornsOnFastDays
open Catalog

def paragraph1 : List String := ["משנה:", "בַּתַּעֲנִיּוֹת", "בְּשֶׁל", "זְכָרִים", "כְּפוּפִין", "וּפִיו", "מְצוֹפֶּה", "כֶסֶף", "וּשְׁתֵּי", "חֲצוֹצְרוֹת", "בָּאֶמְצַע.", "שׁוֹפָר", "מְקַצֵּר", "וַחֲצוֹצְרוֹת", "מַאֲרִיכוֹת", "שֶׁמִּצְוַת", "הַיּוֹם", "בַּחֲצוֹצְרוֹת:"]
def paragraph2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "יוֹנָה.", "כְּדֵי", "שֶׁיְּכוּפוּ", "אֶת", "לִבָּם", "בִּתְפִילָּה."]

def words : List String := paragraph1 ++ paragraph2
abbrev horn (fastDay : Bool) : String := if fastDay then "bent" else "straight"
abbrev longer (fastDay : Bool) : String := if fastDay then "trumpets" else "shofar"

theorem textualCase  :
    ((words.drop 1).take 4 = ["בַּתַּעֲנִיּוֹת", "בְּשֶׁל", "זְכָרִים", "כְּפוּפִין"]) ∧
    (horn true = "bent" ∧ longer true = "trumpets") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 4 = ["כְּדֵי", "שֶׁיְּכוּפוּ", "אֶת", "לִבָּם"]) ∧
    (horn true ≠ horn false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BentHornsOnFastDays
