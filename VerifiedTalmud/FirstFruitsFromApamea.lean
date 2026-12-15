import VerifiedTalmud.Catalog
/-! 6:4:7. The first flag marks First Fruits (as against heave), the second produce from abroad. First Fruits remain the owner’s responsibility until delivered. The Jerusalem Talmud’s Rebbi Hoshaia is the catalog’s rabbi-oshaya. Heave is not the owner’s responsibility, so accepting it would send priests chasing after it abroad. -/
namespace Talmud.FirstFruitsFromApamea
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן", "אֲרִיסְטוֹן", "הֵבִיאו", "בִּיכּוּרִים", "מֵאִיסְפַּמֵּיָא", "וְקִיבְּלוּ", "מִמֶּנּוּ.", "וְיָבִיא", "תְרוּמָה.", "אָמַר", "רִבִּי", "הוֹשַׁעְיָה", "בִּיכּוּרִים", "בַּאֲחֵרַיּוּת", "בַּעֲלִים.", "תְּרוּמָה", "אֵינָה", "בַּאֲחֵרַיּוּת", "בַּעֲלִים.", "אִם", "אָמַר", "אַתְּ", "כֵּן", "אַף", "הֵן", "מְרַדְּפִין", "אַחֲרֵיהֶם", "לְשָׁם."]

abbrev accepted (firstFruits fromAbroad : Bool) : Bool := firstFruits || !fromAbroad

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 10).take 3 = ["אָמַר", "רִבִּי", "הוֹשַׁעְיָה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 13).take 2 = ["בִּיכּוּרִים", "בַּאֲחֵרַיּוּת"]) ∧
    (accepted true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 16).take 3 = ["תְּרוּמָה", "אֵינָה", "בַּאֲחֵרַיּוּת"]) ∧
    (accepted false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstFruitsFromApamea
