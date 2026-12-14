import VerifiedTalmud.Catalog
/-! 6:1:4–5. The flags record that he divorced her and that he paid her settlement in full. This applies the ruling to the case stated, a man who divorces and has not paid. -/
namespace Talmud.MaintenanceUntilPaid
open Catalog

def paragraph4 : List String := ["הוֹרֵי", "רִבִּי", "יִצְחָק", "בְּהֵן", "דְּמַשְׁבִּיק", "אִינְתְּתֵיהּ", "וְלָא", "מְמָרֵק", "לָהּ", "פּוֹרְנָהּ.", "שֶׁהוּא", "מַעֲלֶה", "לָהּ", "מְזוֹנוֹת", "עַד", "שָׁעָה", "שֶׁהוּא", "מְמָרְקָהּ."]
def paragraph5 : List String := ["רִבִּי", "רְדִיפָה", "רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "בּוּן", "בַּר", "כָּהֲנָא.", "דְּלָא", "מְחַסֵּר", "לָהּ.", "בְּסֶתֶר", "לָמָּה", "נוֹטֵל.", "מִפְּנֵי", "צַעֲרוֹ", "שֶׁמִּצְטָעֵר", "עִמָּהּ."]

def words : List String := paragraph4 ++ paragraph5
abbrev owesFood (divorced paid : Bool) := !divorced || !paid

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 2).take 1 = ["יִצְחָק"]) else
  if p = «rebbi-redifa» then decide ((words.drop 19).take 1 = ["רְדִיפָה"]) else
  false

theorem textualCase (d p : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rebbi-redifa» = true ∧
     (words.drop 10).take 8 = ["שֶׁהוּא", "מַעֲלֶה", "לָהּ", "מְזוֹנוֹת", "עַד", "שָׁעָה", "שֶׁהוּא", "מְמָרְקָהּ."]) ∧
    (owesFood d p = false ↔ d = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rebbi-redifa» = true ∧
     (words.drop 33).take 4 = ["מִפְּנֵי", "צַעֲרוֹ", "שֶׁמִּצְטָעֵר", "עִמָּהּ."]) ∧
    (owesFood true false = true ∧ owesFood d false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MaintenanceUntilPaid
