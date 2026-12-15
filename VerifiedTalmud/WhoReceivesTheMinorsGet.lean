import VerifiedTalmud.Catalog
/-! 6:2:5. The first flag marks a definitive marriage, the second a girl with understanding; 0 is she, 1 her father. Once married, or if she has understanding, she receives it; an underage girl without understanding, her father. The first flag marks a girl who keeps her bill, the second one who sets aside the other object given with it. One who later produces her bill and distinguishes it understands divorce. -/
namespace Talmud.WhoReceivesTheMinorsGet
open Catalog

def words : List String := ["נִישֵּׂאת", "הִיא", "לֹא", "אָבִיהָ.", "קְטַנָּה", "אָבִיהָ", "לֹא", "הִיא.", "נִיסֵּית", "בֵּין", "הִיא", "בֵין", "אָבִיהָ.", "אִם", "יֵשׁ", "בָּהּ", "דַּעַת", "הִיא", "לֹא", "אָבִיהָ.", "אֵי", "זוֹ", "הִיא", "קְטַנָּה", "שֶׁהִיא", "צְרִיכָה", "לְהִתְגָּרֵשׁ.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "כָּל", "שֶׁנּוֹתְנִין", "לָהּ", "גִּיטָּהּ", "וְדָבָר", "אַחֵר", "עִמּוֹ", "וְהִיא", "מוֹצִיאָה", "אוֹתוֹ", "לְאַחַר", "זְמָן."]

abbrev receiver (married understanding : Bool) : Nat := if married || understanding then 0 else 1
abbrev knowsHerGet (keepsGet returnsOther : Bool) : Bool := keepsGet && returnsOther

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 8 = ["נִישֵּׂאת", "הִיא", "לֹא", "אָבִיהָ.", "קְטַנָּה", "אָבִיהָ", "לֹא", "הִיא."]) ∧
    (receiver true u = 0 ∧ receiver false false = 1) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 12 = ["כָּל", "שֶׁנּוֹתְנִין", "לָהּ", "גִּיטָּהּ", "וְדָבָר", "אַחֵר", "עִמּוֹ", "וְהִיא", "מוֹצִיאָה", "אוֹתוֹ", "לְאַחַר", "זְמָן."]) ∧
    (knowsHerGet true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WhoReceivesTheMinorsGet
