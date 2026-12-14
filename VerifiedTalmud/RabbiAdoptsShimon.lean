import VerifiedTalmud.Catalog
/-! 85a:20. Record the relation reported by Rabbi Ḥiyya. Rabbi taught the view anonymously as that of the Sages. Rabbi Ḥiyya is only the reporter. -/
namespace Talmud.RabbiAdoptsShimon
open Catalog

def words : List String := ["והיינו", "דאמר", "רבי", "חייא", "ראה", "רבי", "דבריו", "של", "רבי", "שמעון", "בכסוי", "הדם", "ושנאו", "בלשון", "חכמים"]

abbrev adopted (p : Person) : Option Person := if p = «rabi» then some «shimon-bar-yochai» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 3).take 1 = ["חייא"]) else
  if p = «rabi» then decide ((words.drop 4).take 2 = ["ראה", "רבי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 9).take 1 = ["שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 8 = ["ראה", "רבי", "דבריו", "של", "רבי", "שמעון", "בכסוי", "הדם"]) ∧
    (adopted «rabi» = some «shimon-bar-yochai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 3 = ["ושנאו", "בלשון", "חכמים"]) ∧
    (adopted «rabbi-chiyya» = none ∧ adopted «shimon-bar-yochai» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiAdoptsShimon
