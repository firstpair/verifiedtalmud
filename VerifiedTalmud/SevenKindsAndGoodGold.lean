import VerifiedTalmud.Catalog
/-! 4:4:5–6. Each description consists of the word gold and one qualifier after the three-word introduction. Compare the three-word clauses for keeping gold at home and carrying it along. Both begin with the same word. -/
namespace Talmud.SevenKindsAndGoodGold
open Catalog

def paragraph5 : List String := ["שִׁבְעָה", "זְהָבִים", "הֵן.", "זָהָב", "טוֹב.", "זָהָב", "טָהוֹר.", "זָהָב", "סָגוּר.", "זָהָב", "מוּפַז.", "זָהָב", "מְזוקָּק.", "זָהָב", "שָּׂחוּט.", "זָהָב", "פַּרְוַיִים."]
def paragraph6 : List String := ["זָהָב", "טוֹב.", "כְּמַשְׁמָעוֹ.", "[וּזֲהַב", "הָאָרֶץ", "הַהִוא", "טוֹב.]", "אָמַר", "רִבִּי", "יִצְחָק.", "טוֹבוֹי", "דִי", "בְבֵייתֵיהּ.", "טוֹבוֹי", "דוּ", "בִלְוִויָיתֵיהּ."]

def words : List String := paragraph5 ++ paragraph6
abbrev kinds := (paragraph5.drop 3).length / 2
abbrev praise := paragraph6.drop 10

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 24).take 3 = ["אָמַר", "רִבִּי", "יִצְחָק."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 3 = ["שִׁבְעָה", "זְהָבִים", "הֵן."] ∧
     (words.drop 3).take 2 = ["זָהָב", "טוֹב."] ∧
     (words.drop 15).take 2 = ["זָהָב", "פַּרְוַיִים."]) ∧
    (kinds = 7 ∧ (paragraph5.drop 3).length % 2 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 27).take 6 = ["טוֹבוֹי", "דִי", "בְבֵייתֵיהּ.", "טוֹבוֹי", "דוּ", "בִלְוִויָיתֵיהּ."]) ∧
    (praise.length = 6 ∧ praise.head? = (praise.drop 3).head?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenKindsAndGoodGold
