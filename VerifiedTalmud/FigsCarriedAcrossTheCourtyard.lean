import VerifiedTalmud.Catalog
/-! 3:1:4. Holding ordinary use of a qualifying courtyard fixed, the destination matters to Rabbi Yose bar Yehuda. Rabbi treats passage through the courtyard as sufficient. For figs intended for an unguarded courtyard, the permission to return them after entry into the house disappears precisely with deliberate entry. -/
namespace Talmud.FigsCarriedAcrossTheCourtyard
open Catalog

def words : List String := ["תַּנֵּי", "וְכוּלָּן", "שֶׁנִּכְנְסוּ", "מִשָּׂדֶה", "לָעִיר", "נִטְבְּלוּ.", "מַתְנִיתָא", "דְּרִבִּי.", "דְּתַנֵּי", "הֵבִיא", "תְאֵנִים", "מִן", "הַשָּׂדֶה", "לְאוֹכְלָן", "בַּחֲצֵירוֹ", "שֶׁאֵינָהּ", "מִשְׁתַּמֶּרֶת", "וְשָׁכַח", "וְהִכְנִיסָן", "לְתוֹךְ", "בֵּיתוֹ", "אוֹ", "שֶׁהִכְנִיסוּם", "הַתִּינוֹקוֹת", "הֲרֵי", "זֶה", "מַחֲזִירָן", "לִמְקוֹמָן", "וְאוֹכֵל.", "לֹא", "אָמְרוּ", "אֶלָּא", "שׁוֹגֵג", "הָא", "מֵזִיד", "אָסוּר.", "מָאן", "תַּנִּיתָהּ", "רִבִּי.", "דְּתַנֵּי", "הֵבִיא", "תְאֵנִים", "מִן", "הַשָּׂדֶה", "וְהֶעֱבִירָן", "לַחֲצֵירוֹ", "לְאוֹכְלָן", "בְּרֹאשׁ", "גַּגַּוֹ", "רִבִּי", "מְחַיֵיב", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה", "פוֹטֵר.", "הֲוֵי", "מָאן", "תַּנָּא", "הַמַּעֲבִיר", "תְּאֵינִים", "בַּחֲצֵירוֹ", "לִקְצוֹת.", "הָא", "לֹא", "לִקְצוֹת", "חַיָיב."]

def liable (passesThrough rabbi : Bool) := !passesThrough || rabbi
def canReturn (deliberate : Bool) := !deliberate

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 49).take 1 = ["רִבִּי"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 51).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 44).take 12 = ["וְהֶעֱבִירָן", "לַחֲצֵירוֹ", "לְאוֹכְלָן", "בְּרֹאשׁ", "גַּגַּוֹ", "רִבִּי", "מְחַיֵיב", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה", "פוֹטֵר."]) ∧
    (liable t true ≠ liable t false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 17).take 12 = ["וְשָׁכַח", "וְהִכְנִיסָן", "לְתוֹךְ", "בֵּיתוֹ", "אוֹ", "שֶׁהִכְנִיסוּם", "הַתִּינוֹקוֹת", "הֲרֵי", "זֶה", "מַחֲזִירָן", "לִמְקוֹמָן", "וְאוֹכֵל."] ∧
     (words.drop 29).take 7 = ["לֹא", "אָמְרוּ", "אֶלָּא", "שׁוֹגֵג", "הָא", "מֵזִיד", "אָסוּר."]) ∧
    (canReturn d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FigsCarriedAcrossTheCourtyard
