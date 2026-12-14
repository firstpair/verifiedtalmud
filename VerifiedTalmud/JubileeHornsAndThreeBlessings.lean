import VerifiedTalmud.Catalog
/-! 3:5:1–2. The flags mark the Jubilee and Rebbi Jehudah’s view. He blows rams’ horns on New Year’s Day and mountain goats’ horns on the Jubilee. The verses yield Malkhiot, Zikhronot and Shofarot, one each, and the Day of Atonement of the Jubilee repeats them. -/
namespace Talmud.JubileeHornsAndThreeBlessings
open Catalog

def paragraph1 : List String := ["משנה:", "שָׁוֶה", "הַיּוֹבֵל", "לְרֹאשׁ", "הַשָּׁנָה", "לַתְּקִיעָה", "וְלַבְּרָכוֹת.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "בְּרֹאשׁ", "הַשָּׁנָה", "תּוֹקְעִין", "בְּשֶׁל", "זְכָרִים", "וּבַיּוֹבֵל", "בְּשֶׁל", "יְעֵלִים:"]
def paragraph2 : List String := ["הלכה:", "אֲנִי", "יְי", "אֱל‍ֹהֵיכֶ‍ם.", "אֵילּוּ", "הַמַּלְכִיּוֹת.", "זִכְרוֹן", "תְּרוּעָה", "אֵילּוּ", "הַזִּכְרוֹנוֹת.", "שׁוֹפַר", "תְּרוּעָה.", "אֵילּוּ", "הַשּׁוֹפָרוֹת.", "עַד", "כְּדוֹן", "רֹאשׁ", "הַשָּׁנָה.", "יוֹבֵל.", "וְהַ‍עֲבַרְתָּ", "שׁוֹפַר", "תְּרוּעָה", "בַּחוֹדֶשׁ", "הַשְּׁבִיעִי", "בֶּ‍עָשׂוֹר", "לַחוֹדֶשׁ", "בְּיוֹם", "הַכִּפּוּרִים.", "שֶׁאֵין", "תַּלְמוּד", "לוֹמַר", "בַּחוֹדֶשׁ", "הַשְּׁבִיעִי.", "מַה", "תַלְמוּד", "לוֹמַר", "בַּחוֹדֶשׁ", "הַשְּׁבִיעִי.", "אֶלָּא", "כָל", "מַה", "שֶׁאַתְּ", "עוֹשֶׂה", "בְרֹאשׁ", "הַשָּׁנָה", "הֲוִי", "עוֹשֶׂה", "בֶעָשׂוֹר", "לַחוֹדֶשׁ.", "מַה", "כָאן", "מַלְכִיּוֹת", "זִכְרוֹנוֹת", "וְשׁוֹפָרוֹת", "אַף", "כָּאן", "מַלְכִיּוֹת", "זִכְרוֹנוֹת", "וְשׁוֹפָרוֹת."]

def words : List String := paragraph1 ++ paragraph2
abbrev ramHorn (jubilee yehudah : Bool) := !(jubilee && yehudah)
abbrev blessings (malkhiot zikhronot shofarot : Nat) : Nat := malkhiot + zikhronot + shofarot

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 3 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר"]) else
  false

theorem textualCase (y j : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 8 = ["בְּרֹאשׁ", "הַשָּׁנָה", "תּוֹקְעִין", "בְּשֶׁל", "זְכָרִים", "וּבַיּוֹבֵל", "בְּשֶׁל", "יְעֵלִים:"]) ∧
    (ramHorn false y = true ∧ ramHorn true true = false ∧ ramHorn j false = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases j <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 6 = ["אֵילּוּ", "הַמַּלְכִיּוֹת.", "זִכְרוֹן", "תְּרוּעָה", "אֵילּוּ", "הַזִּכְרוֹנוֹת."]) ∧
    (blessings 1 1 1 = 3 ∧ blessings n 0 0 = n) := by
  refine ⟨by decide, ?_⟩
  unfold blessings
  omega

end Talmud.JubileeHornsAndThreeBlessings
