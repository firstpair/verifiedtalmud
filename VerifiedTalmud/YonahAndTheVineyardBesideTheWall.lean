import VerifiedTalmud.Catalog
/-! 5:2:8–9. Use the ordering explicitly inferred in the discussion following the adjacent vineyard. A nonempty interval beginning at reconstruction and excluding the later event is equivalent to strict precedence. Every intermediate date splits the elapsed interval into the two elapsed portions. The strict ordering specifies no fixed number of years. -/
namespace Talmud.YonahAndTheVineyardBesideTheWall
open Catalog

def paragraph8 : List String := ["רִבִּי", "יוֹנָה", "בְשֵׁם", "רִבִּי", "זְעִירָה", "אֲפִילוּ", "כֶרֶם", "שֶׁהָיָה", "סָמוּךְ", "לַחוֹמָה", "הָיָה", "נִפְדֶּה."]
def paragraph9 : List String := ["אָמַר", "רִבִּי", "אָחָא", "זֹאת", "אוֹמֶרֶת", "שֶׁבֵּית", "הַמִּקְדָּשׁ", "עָתִיד", "לְהִיבָּנוֹת", "קוֹדֶם", "לְמַלְכוּת", "בֵּית", "דָּוִד", "דִּכְתִיב", "וְדַם", "עֵנָב", "תִּשְׁתֶּה", "חָמֶר.", "וְאַתְּ", "אָמַר", "הָכֵין."]

def words : List String := paragraph8 ++ paragraph9
abbrev interval (temple kingdom t : Nat) := temple ≤ t ∧ t < kingdom

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 0).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rav-zera» then decide ((words.drop 3).take 2 = ["רִבִּי", "זְעִירָה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 5).take 7 = ["אֲפִילוּ", "כֶרֶם", "שֶׁהָיָה", "סָמוּךְ", "לַחוֹמָה", "הָיָה", "נִפְדֶּה."] ∧
     (words.drop 17).take 8 = ["שֶׁבֵּית", "הַמִּקְדָּשׁ", "עָתִיד", "לְהִיבָּנוֹת", "קוֹדֶם", "לְמַלְכוּת", "בֵּית", "דָּוִד"]) ∧
    ((∃ t, interval a b t) ↔ a < b) := by
  refine ⟨by decide, ?_⟩
  unfold interval; constructor
  · rintro ⟨t,h⟩; omega
  · intro h; exact ⟨a, by omega⟩

theorem consequence (a b t : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 21).take 4 = ["קוֹדֶם", "לְמַלְכוּת", "בֵּית", "דָּוִד"] ∧
     (words.drop 26).take 4 = ["וְדַם", "עֵנָב", "תִּשְׁתֶּה", "חָמֶר."]) ∧
    (interval a b t → (b-a = (t-a)+(b-t) ∧ 0 < b-t)) := by
  refine ⟨by decide, ?_⟩
  unfold interval
  omega

end Talmud.YonahAndTheVineyardBesideTheWall
