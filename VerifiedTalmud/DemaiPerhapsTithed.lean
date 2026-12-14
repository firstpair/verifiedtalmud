import VerifiedTalmud.Catalog
/-! 9:11:10. Rabbi Yosei from Rabbi Abbahu, and Rabbi Ḥizkiya from Rabbi Yehuda ben Pazi. Rabbi Yosei, who cites Rabbi Abbahu, is taken as the amora Rabbi Yosei bar Zevida. Both possibilities stand: perhaps he tithed and perhaps he did not. -/
namespace Talmud.DemaiPerhapsTithed
open Catalog

def words : List String := ["דְּמַאי", "רִבִּי", "יוֹסֵי", "בְשֵּׁם", "רִבִּי", "אַבָּהוּ", "רִבִּי", "חִזְקִיָּה", "בְשֵׁם", "רִבִּי", "יוּדָה", "בֶּן", "פָּזִי", "דְּמַאי", "דָּמִי", "תִיקֵּן.", "דָּמִי", "לֹא", "תִיקֵּן."]

def chain (p : Person) : Nat := if p = «rabbi-yose-b-zevida» then 1 else if p = «rabbi-abahu» then 1 else if p = «rabbi-hizkiyah» then 2 else if p = «rabbi-yehudah-b-pazi» then 2 else 0
abbrev doubtful (mayHave mayNotHave : Bool) : Bool := mayHave && mayNotHave

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 1).take 5 = ["רִבִּי", "יוֹסֵי", "בְשֵּׁם", "רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-abahu» then decide ((words.drop 3).take 3 = ["בְשֵּׁם", "רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-hizkiyah» then decide ((words.drop 6).take 3 = ["רִבִּי", "חִזְקִיָּה", "בְשֵׁם"]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 9).take 4 = ["רִבִּי", "יוּדָה", "בֶּן", "פָּזִי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 1).take 12 = ["רִבִּי", "יוֹסֵי", "בְשֵּׁם", "רִבִּי", "אַבָּהוּ", "רִבִּי", "חִזְקִיָּה", "בְשֵׁם", "רִבִּי", "יוּדָה", "בֶּן", "פָּזִי"]) ∧
    (chain «rabbi-yose-b-zevida» = chain «rabbi-abahu» ∧ chain «rabbi-hizkiyah» = chain «rabbi-yehudah-b-pazi» ∧ chain «rabbi-yose-b-zevida» ≠ chain «rabbi-hizkiyah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 13).take 6 = ["דְּמַאי", "דָּמִי", "תִיקֵּן.", "דָּמִי", "לֹא", "תִיקֵּן."]) ∧
    (doubtful true true = true ∧ doubtful true false = false ∧ doubtful false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DemaiPerhapsTithed
