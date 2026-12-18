import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CabbageVolunteer
open Catalog
set_option autoImplicit false

def allowed (p : Person) (c t : Nat) := p=«shimon-bar-yochai» ∧ (c≤t ∧ c=0)

def attribution1 : List String := ["משנה:", "הַפִּיגָם", "וְהָרִיבוֹזִין", "הַשּׁוֹטִין", "וְהַחֲלוֹגְלוּגוֹת", "כּוּסְבָּר", "שֶבְּהָרִים", "וְכַרַפְסְ", "שֶׁבַּנְּהָרוֹת", "וְגַרְגִּר", "(שֶׁבַּנְּהָרוֹת)", "שֶׁל", "אֶפֶר", "פְּטוּרִין", "מִן", "הַמַּעְשְׂרוֹת", "וְנִלְקָחִין", "מִכָּל", "אָדָם", "בַּשְּׁבִיעִית", "שֶׁאֵין", "כְּיוֹצֵא", "בָהֶן", "נִשְׁמָר.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "סְפִיחֵי", "חַרְדָּל", "מוּתָּרִין", "שֶׁלֹּא", "נֶחְשְׁדוּ", "עֲלֵיהֶן", "עוֹבְרֵי", "עֲבֵירָה.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "כָּל", "הַסְּפִיחִין", "מוּתָּרִין", "חוּץ", "מִסְּפִיחֵי", "כְּרוּב", "שֶׁאֵין", "כְּיוֹצֵא", "בָהֶן", "בְּיַרְקוֹת", "שָׂדֶה", "וַחֲכָמִים", "אוֹמְרִים", "כָּל", "הַסְּפִיחִין", "אֲסוּרִין."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution1.drop 24).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem whole (c t : Nat) (h : c≤t) : (participant «rabbi-yehudah-b-ilai» = true) ∧
    ((¬allowed «shimon-bar-yochai» c t ↔ 0<c) ∧ (allowed «shimon-bar-yochai» c t → t-c=t)) := by
  refine ⟨by decide, ?_⟩
  unfold allowed at *
  grind

theorem portion (c t : Nat) (h : c≤t) : (participant «rabbi-yehudah-b-ilai» = true) ∧
    ((0<t-c ↔ c<t) ∧ allowed «shimon-bar-yochai» 0 (t-c) ∧ (t-c=t ↔ allowed «shimon-bar-yochai» c t)) := by
  refine ⟨by decide, ?_⟩
  unfold allowed at *
  grind

end Talmud.CabbageVolunteer
