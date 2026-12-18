import VerifiedTalmud.Catalog
/-! 6:1:3. The flag says whether the text reads carders. The alternative reading refers to flax. -/
namespace Talmud.SpinnersOrCarders
open Catalog

def words : List String := ["אֲנָן", "תַּנִּינָן.", "מוֹצְרוֹת.", "אִית", "תַּנָּיֵי", "תַנָּי.", "מוֹזְרוֹת.", "מָאן", "דָּמַר.", "מוֹצְרוֹת.", "מָצְרָן", "עִמֵּר.", "וּמָאן", "דָּמַר.", "מוֹזְרוֹת.", "שָׁזְרָן", "כִּיתָּן."]

abbrev fiber2205 (carders : Bool) : String := if carders then "wool" else "flax"

theorem textualCase  :
    ((words.drop 7).take 5 = ["מָאן", "דָּמַר.", "מוֹצְרוֹת.", "מָצְרָן", "עִמֵּר."]) ∧
    (fiber2205 true = "wool") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["וּמָאן", "דָּמַר.", "מוֹזְרוֹת.", "שָׁזְרָן", "כִּיתָּן."]) ∧
    (fiber2205 false = "flax") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpinnersOrCarders
