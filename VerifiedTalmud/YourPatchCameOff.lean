import VerifiedTalmud.Catalog
/-! 4:3:3. In civil suits anybody may argue for credit or debit; the “etc.” continues the mishna, by which in capital suits anybody may argue for acquittal but not for conviction. The first flag marks a civil suit, the second an argument for credit. Rebbi Immi (written רבי מי, the Jerusalem Talmud’s short spelling of רבי אימי, rendered “Immi” in the English) asked before Rebbi Joḥanan whether even they may argue; Rebbi Joḥanan dismissed the question. The function maps the questioner to the Sage he asked. -/
namespace Talmud.YourPatchCameOff
open Catalog

def words : List String := ["דִּינֵי", "מָמוֹנוֹת", "הַכֹּל", "מְלַמְּדִין", "זְכוּת", "וְחוֹבָה", "כול׳.", "רִבִּי", "מִּי", "בְעָא", "קוֹמֵי", "רִבִּי", "יוֹחָנָן.", "אֲפִילוּ", "נוֹאֵף", "וְנוֹאֶפֶת.", "אָמַר", "לֵיהּ.", "אִיתְקְלַף", "מַרְקוּעָךְ."]

abbrev mayArgue (civil forCredit : Bool) : Bool := civil || forCredit
abbrev askedBefore (p : Person) : Person := if p = «rabbi-ammi» then «rabbi-yochanan-b-napacha» else p

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 7).take 2 = ["רִבִּי", "מִּי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 4 = ["הַכֹּל", "מְלַמְּדִין", "זְכוּת", "וְחוֹבָה"]) ∧
    (mayArgue true f = true ∧ mayArgue false false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 3 = ["אֲפִילוּ", "נוֹאֵף", "וְנוֹאֶפֶת."]) ∧
    (askedBefore «rabbi-ammi» = «rabbi-yochanan-b-napacha» ∧ mayArgue false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YourPatchCameOff
