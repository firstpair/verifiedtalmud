import VerifiedTalmud.Catalog
/-! 8:4:4. A true flag marks lime formed like an egg; false marks beaten lime. The same function is applied to the other state of the lime. -/
namespace Talmud.PlasterShapedOrBeaten
open Catalog

def words : List String := ["אָמַר", "רִבִּי.", "נִרְאִין", "דִּבְרֵי", "רִבִּי", "יְהוּדָה", "בְּעָשׂוּי", "כְבֵיצָה.", "וְדִבְרֵי", "רִבִּי", "נְחֶמְיָה", "בְחָבוּט."]

def preferred (eggShaped : Bool) : Person := if eggShaped then «rabbi-yehudah-b-ilai» else «rabbi-nehemiyah»

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 2 = ["אָמַר", "רִבִּי."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 3 = ["רִבִּי", "יְהוּדָה", "בְּעָשׂוּי"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 9).take 3 = ["רִבִּי", "נְחֶמְיָה", "בְחָבוּט."]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 2).take 6 = ["נִרְאִין", "דִּבְרֵי", "רִבִּי", "יְהוּדָה", "בְּעָשׂוּי", "כְבֵיצָה."]) ∧
    (preferred true = «rabbi-yehudah-b-ilai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 8).take 4 = ["וְדִבְרֵי", "רִבִּי", "נְחֶמְיָה", "בְחָבוּט."]) ∧
    (preferred false = «rabbi-nehemiyah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlasterShapedOrBeaten
