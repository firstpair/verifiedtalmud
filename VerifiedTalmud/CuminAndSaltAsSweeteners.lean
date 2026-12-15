import VerifiedTalmud.Catalog
/-! 9:5:2–4. The first flag says the items are seasonings, the second that they serve the same use. They taught it of sweeteners, items used together, which combine; others do not. Rebbi Eleazar here is taken as rabbi-elazar-b-pedat, as usual in the Jerusalem Talmud. The first flag says the other mishna speaks of one who dyes, the second that this one speaks of one who carries out material to dye: two different acts, so the measures do not conflict. Rebbi Yose ben Rebbi Abun then glosses אשלג. -/
namespace Talmud.CuminAndSaltAsSweeteners
open Catalog

def paragraph2 : List String := ["הלכה:", "ה׳.", "וְקַשְׁיָא.", "כָּמוּן", "וּמֶלַח", "מִצְטָרְפִין.", "רִבִּי", "אִילָא", "בְשֵׁם", "רִבִּי", "אֶלְעָזָר.", "בְּמִינֵי", "מְתִיקָה", "שָׁנוּ."]
def paragraph3 : List String := ["תַּמָּן", "תַּנִּינָן.", "שִׁיעוּר", "הַמְלַבֵּן", "הַמְנַפֵּס", "וְהַצּוֹבֵעַ", "וְהַטּוֹוֶה.", "וְהָכָא", "אַתְּ", "אָמַר", "הָכֵין.", "תַּמָּן", "בְּצוֹבֵעַ.", "בְּרַם", "הָכָא", "בְּמוֹצִיא", "לִצְבוּעַ."]
def paragraph4 : List String := ["נֶתֶר.", "נִטְרוֹן.", "בִּירִית.", "בִּירִיתָה.", "קְימוּן.", "קַלְיָא.", "אָשְׁלָג.", "רִבִּי", "יוּסֵי", "בֵּירִבִּי", "בּוּן", "אָמַר.", "אצרות", "רֵוח."]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev combine (seasonings sameUse : Bool) : Bool := seasonings && sameUse
abbrev noContradiction (thereDyes hereCarriesToDye : Bool) : Bool := thereDyes && hereCarriesToDye

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 6).take 3 = ["רִבִּי", "אִילָא", "בְשֵׁם"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 8).take 3 = ["בְשֵׁם", "רִבִּי", "אֶלְעָזָר."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 38).take 4 = ["רִבִּי", "יוּסֵי", "בֵּירִבִּי", "בּוּן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 11).take 3 = ["בְּמִינֵי", "מְתִיקָה", "שָׁנוּ."]) ∧
    (combine true true = true ∧ combine s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 27).take 4 = ["בְּרַם", "הָכָא", "בְּמוֹצִיא", "לִצְבוּעַ."]) ∧
    (noContradiction true true = true ∧ noContradiction t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.CuminAndSaltAsSweeteners
