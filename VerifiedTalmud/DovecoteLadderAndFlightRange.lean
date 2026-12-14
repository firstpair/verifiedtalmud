import VerifiedTalmud.Catalog
/-! 2:5:2–3. The flag says the ladder stands to the right of the dovecote. The mishna’s four cubits apply to the right side, the side a marten would leap from; to the left he may set it up at once. He reconciles the fifty cubits with the larger figure: doves feed within fifty cubits but fly even four mil, eight thousand cubits. -/
namespace Talmud.DovecoteLadderAndFlightRange
open Catalog

def paragraph2 : List String := ["הלכה:", "מַרְחִיקִין", "אֶת", "הַסּוּלָּם", "כול׳", "עַד", "כְּחֶזְקָתוֹ.", "אָמַר", "רִבִּי", "לָעְזָר.", "הָדָא", "דְתֵימַר", "לְיָמִין.", "אֲבָל", "לִשְׂמֹאל", "זוֹקֵף", "מִיַּד."]
def paragraph3 : List String := ["הָכָה", "אַתֲּ", "מַר.", "נ̇", "אַמָּה", "וּלְהַלָּן", "אַתֲּ", "מַר.", "ל̇", "רִיס.", "אָמַר", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן.", "לְעִנְיַין", "לִרְעוֹת", "רוֹעָה", "הִיא", "נֹ", "אַמָּה.", "לֲעִנְיַין", "לִפְרוֹחַ", "פּוֹרַחַת", "אֲפִילוּ", "עַד", "ד̇", "מִיל."]

def words : List String := paragraph2 ++ paragraph3
abbrev ladderDistance (rightSide : Bool) : Nat := if rightSide then 4 else 0
abbrev doveRange (flying : Bool) : Nat := if flying then 4 * 2000 else 50

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 7).take 3 = ["אָמַר", "רִבִּי", "לָעְזָר."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 27).take 5 = ["אָמַר", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 10).take 3 = ["הָדָא", "דְתֵימַר", "לְיָמִין."]) ∧
    (ladderDistance true = 4 ∧ ladderDistance false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 38).take 7 = ["לֲעִנְיַין", "לִפְרוֹחַ", "פּוֹרַחַת", "אֲפִילוּ", "עַד", "ד̇", "מִיל."]) ∧
    (doveRange false = 50 ∧ doveRange true = 8000) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DovecoteLadderAndFlightRange
